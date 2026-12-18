-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_vn
import model.Sim
import model.Trie

/-!
# files/calls_vn_tab.lean

The joined program of files/calls_vn.lean and its pc map onto
files/vnode.lean's program, as literals, and the checks of them the
kernel runs (PLAN.md, grains c22 and c23; files/calls_fdg_tab.lean is
the descriptor side's): every instruction of the joined program is a
stutter (it writes no word and no local vnode.lean's program has), a
match (vnode.lean's own instruction at the mapped place) or one of three
kinds of named place, each recognised by its text (`namedOK`); and the
one fact of the joined text the simulation needs, that a set of places
is entered only with an empty hand (`hand_at`). files/calls_vn_sim.lean
argues the named places and is the simulation.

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
  (524), next where that test goes with none (537).
-/

set_option warningAsError true

namespace Files.CallsVn
open Model

set_option maxRecDepth 100000 in
-- BEGIN prog
def progL : List Instr :=
    [
      .br .tt 6295,   -- 0
      .choose "again" (.lit 2),   -- 1
      .br (.ne (.var "again") (.lit 0)) 5598,   -- 2
      .br (.and (.eq (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 5596,   -- 3
      .choose "dirfd" (.lit 18446744073709551616),   -- 4
      .choose "atflags" (.lit 18446744073709551616),   -- 5
      .choose "mode" (.lit 18446744073709551616),   -- 6
      .choose "flags" (.lit 18446744073709551616),   -- 7
      .choose "n" (.lit 18446744073709551616),   -- 8
      .choose "kind" (.lit 6),   -- 9
      .br (.eq (.var "kind") (.lit 0)) 1207,   -- 10
      .choose "cok" (.lit 2),   -- 11
      .br (.eq (.var "cok") (.lit 0)) 15,   -- 12
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 13
      .jmp 1206,   -- 14
      .choose "ce" (.lit 2),   -- 15
      .choose "a" (.lit 2),   -- 16
      .br (.and (.ne (.var "ce") (.lit 0)) (.and (.ne (.var "a") (.lit 0)) (.ne (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)))) 80,   -- 17
      .assign "op" (.lit 7),   -- 18
      .br (.eq (.var "hf") (.lit 0)) 30,   -- 19
      .choose "mf" (.lit 3),   -- 20
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 21
      .load "e" (Ref.at "fext" (.var "mf")),   -- 22
      .br (.ne (.var "e") (.lit 0)) 29,   -- 23
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 24
      .br (.eq (.var "ok") (.var "e")) 28,   -- 25
      .assign "hf" (.var "mf"),   -- 26
      .jmp 28,   -- 27
      .jmp 29,   -- 28
      .jmp 30,   -- 29
      .assign "h_" (.lit 0),   -- 30
      .assign "h_" (.lit 0),   -- 31
      .assign "h_" (.lit 0),   -- 32
      .assign "op" (.lit 6),   -- 33
      .br (.ne (.var "hf") (.lit 0)) 39,   -- 34
      .assign "f" (.var "hf"),   -- 35
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 36
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 37
      .jmp 39,   -- 38
      .assign "h_" (.lit 0),   -- 39
      .assign "h_" (.lit 0),   -- 40
      .assign "h_" (.lit 0),   -- 41
      .assign "cf" (.var "hf"),   -- 42
      .br (.eq (.var "cf") (.sym "NULL" 0)) 46,   -- 43
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 44
      .jmp 79,   -- 45
      .choose "fr" (.lit 18446744073709551616),   -- 46
      .assign "cr" (.var "fr"),   -- 47
      .assign "op" (.lit 8),   -- 48
      .br (.ne (.var "hf") (.lit 0)) 76,   -- 49
      .assign "f" (.var "hf"),   -- 50
      .assign "hf" (.lit 0),   -- 51
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 52
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 53
      .br (.ne (.var "sn") (.var "ov")) 58,   -- 54
      .assign "ov" (.var "sn"),   -- 55
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 56
      .jmp 54,   -- 57
      .br (.ne (.var "ov") (.lit 1)) 61,   -- 58
      .jmp 75,   -- 59
      .jmp 61,   -- 60
      .prim "file_release(f)",   -- 61
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 62
      .br (.ne (.var "x") (.sym "NULL" 0)) 74,   -- 63
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 64
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 65
      .br (.ne (.var "sn") (.var "ov")) 70,   -- 66
      .assign "ov" (.var "sn"),   -- 67
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 68
      .jmp 66,   -- 69
      .br (.eq (.var "ov") (.lit 1)) 73,   -- 70
      .prim "vnode_release(x)",   -- 71
      .jmp 73,   -- 72
      .jmp 74,   -- 73
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 74
      .jmp 76,   -- 75
      .assign "h_" (.lit 0),   -- 76
      .assign "h_" (.lit 0),   -- 77
      .assign "h_" (.lit 0),   -- 78
      .jmp 1206,   -- 79
      .choose "ce" (.lit 2),   -- 80
      .br (.ne (.var "ce") (.lit 0)) 466,   -- 81
      .choose "a" (.lit 2),   -- 82
      .br (.eq (.var "a") (.lit 0)) 86,   -- 83
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 84
      .jmp 465,   -- 85
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 388,   -- 86
      .assign "op" (.lit 13),   -- 87
      .assign "ls" (.var "hv"),   -- 88
      .assign "lk" (.lit 0),   -- 89
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 105,   -- 90
      .choose "root" (.lit 4),   -- 91
      .br (.ne (.var "root") (.lit 0)) 95,   -- 92
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 93
      .jmp 95,   -- 94
      .br (.ne (.var "root") (.sym "NULL" 0)) 104,   -- 95
      .br (.ne (.var "ls") (.sym "NULL" 0)) 100,   -- 96
      .assign "start" (.var "ls"),   -- 97
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 98
      .jmp 103,   -- 99
      .choose "start" (.lit 3),   -- 100
      .assign "start" (.add (.var "start") (.lit 1)),   -- 101
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 102
      .jmp 104,   -- 103
      .jmp 115,   -- 104
      .choose "m" (.lit 3),   -- 105
      .load "x" (Ref.at "mroot" (.var "m")),   -- 106
      .br (.ne (.var "x") (.sym "NULL" 0)) 110,   -- 107
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 108
      .jmp 110,   -- 109
      .assign "root" (.var "x"),   -- 110
      .br (.ne (.var "root") (.sym "NULL" 0)) 115,   -- 111
      .assign "start" (.var "root"),   -- 112
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 113
      .jmp 115,   -- 114
      .br (.ne (.var "root") (.sym "NULL" 0)) 378,   -- 115
      .assign "stk" (.lit 0),   -- 116
      .assign "cur" (.var "start"),   -- 117
      .assign "nl" (.lit 0),   -- 118
      .choose "wk" (.lit 2),   -- 119
      .br (.ne (.var "wk") (.lit 0)) 133,   -- 120
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 121
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 122
      .br (.ne (.var "sn") (.var "ov")) 127,   -- 123
      .assign "ov" (.var "sn"),   -- 124
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 125
      .jmp 123,   -- 126
      .br (.eq (.var "ov") (.lit 1)) 130,   -- 127
      .prim "vnode_release(cur)",   -- 128
      .jmp 130,   -- 129
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 130
      .assign "cur" (.var "root"),   -- 131
      .jmp 133,   -- 132
      .br .tt 347,   -- 133
      .choose "wk" (.lit 5),   -- 134
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 172,   -- 135
      .choose "lnk" (.lit 4),   -- 136
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 137
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 142,   -- 138
      .choose "lnk" (.lit 4),   -- 139
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 140
      .jmp 138,   -- 141
      .assign "stk" (.var "sq"),   -- 142
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 162,   -- 143
      .choose "nd" (.lit 2),   -- 144
      .br (.ne (.var "nd") (.lit 0)) 158,   -- 145
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 146
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 147
      .br (.ne (.var "sn") (.var "ov")) 152,   -- 148
      .assign "ov" (.var "sn"),   -- 149
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 150
      .jmp 148,   -- 151
      .br (.eq (.var "ov") (.lit 1)) 155,   -- 152
      .prim "vnode_release(cur)",   -- 153
      .jmp 155,   -- 154
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 155
      .jmp 347,   -- 156
      .jmp 161,   -- 157
      .assign "w" (.var "cur"),   -- 158
      .assign "r" (.lit 0),   -- 159
      .jmp 347,   -- 160
      .jmp 171,   -- 161
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 162
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 163
      .br (.ne (.var "sn") (.var "ov")) 168,   -- 164
      .assign "ov" (.var "sn"),   -- 165
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 166
      .jmp 164,   -- 167
      .br (.eq (.var "ov") (.lit 1)) 171,   -- 168
      .prim "vnode_release(lnk)",   -- 169
      .jmp 171,   -- 170
      .jmp 346,   -- 171
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 185,   -- 172
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 173
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 174
      .br (.ne (.var "sn") (.var "ov")) 179,   -- 175
      .assign "ov" (.var "sn"),   -- 176
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 177
      .jmp 175,   -- 178
      .br (.eq (.var "ov") (.lit 1)) 182,   -- 179
      .prim "vnode_release(cur)",   -- 180
      .jmp 182,   -- 181
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 182
      .jmp 347,   -- 183
      .jmp 185,   -- 184
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 198,   -- 185
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 186
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 187
      .br (.ne (.var "sn") (.var "ov")) 192,   -- 188
      .assign "ov" (.var "sn"),   -- 189
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 190
      .jmp 188,   -- 191
      .br (.eq (.var "ov") (.lit 1)) 195,   -- 192
      .prim "vnode_release(cur)",   -- 193
      .jmp 195,   -- 194
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 195
      .jmp 347,   -- 196
      .jmp 198,   -- 197
      .assign "dir" (.var "cur"),   -- 198
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 199
      .choose "sk" (.lit 4),   -- 200
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 214,   -- 201
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 202
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 203
      .br (.ne (.var "sn") (.var "ov")) 208,   -- 204
      .assign "ov" (.var "sn"),   -- 205
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 206
      .jmp 204,   -- 207
      .br (.eq (.var "ov") (.lit 1)) 211,   -- 208
      .prim "vnode_release(dir)",   -- 209
      .jmp 211,   -- 210
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 211
      .jmp 281,   -- 212
      .jmp 214,   -- 213
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 219,   -- 214
      .assign "w" (.var "dir"),   -- 215
      .assign "r" (.lit 0),   -- 216
      .jmp 281,   -- 217
      .jmp 219,   -- 218
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 243,   -- 219
      .choose "m" (.lit 3),   -- 220
      .br (.ne (.var "m") (.sym "NULL" 0)) 242,   -- 221
      .choose "x" (.lit 4),   -- 222
      .br (.ne (.var "x") (.sym "NULL" 0)) 226,   -- 223
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 224
      .jmp 226,   -- 225
      .assign "c" (.var "x"),   -- 226
      .br (.ne (.var "c") (.sym "NULL" 0)) 240,   -- 227
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 228
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 229
      .br (.ne (.var "sn") (.var "ov")) 234,   -- 230
      .assign "ov" (.var "sn"),   -- 231
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 232
      .jmp 230,   -- 233
      .br (.eq (.var "ov") (.lit 1)) 237,   -- 234
      .prim "vnode_release(dir)",   -- 235
      .jmp 237,   -- 236
      .assign "dir" (.var "c"),   -- 237
      .choose "m" (.lit 3),   -- 238
      .jmp 241,   -- 239
      .assign "m" (.sym "NULL" 0),   -- 240
      .jmp 221,   -- 241
      .jmp 243,   -- 242
      .choose "w" (.lit 4),   -- 243
      .br (.ne (.var "w") (.lit 0)) 248,   -- 244
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 245
      .assign "r" (.lit 0),   -- 246
      .jmp 249,   -- 247
      .assign "r" (.lit 1),   -- 248
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 249
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 250
      .br (.ne (.var "sn") (.var "ov")) 255,   -- 251
      .assign "ov" (.var "sn"),   -- 252
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 253
      .jmp 251,   -- 254
      .br (.eq (.var "ov") (.lit 1)) 258,   -- 255
      .prim "vnode_release(dir)",   -- 256
      .jmp 258,   -- 257
      .br (.ne (.var "r") (.lit 0)) 261,   -- 258
      .jmp 281,   -- 259
      .jmp 261,   -- 260
      .choose "m" (.lit 3),   -- 261
      .br (.ne (.var "m") (.sym "NULL" 0)) 281,   -- 262
      .choose "x" (.lit 4),   -- 263
      .br (.ne (.var "x") (.sym "NULL" 0)) 267,   -- 264
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 265
      .jmp 267,   -- 266
      .assign "c" (.var "x"),   -- 267
      .br (.ne (.var "c") (.sym "NULL" 0)) 280,   -- 268
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 269
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 270
      .br (.ne (.var "sn") (.var "ov")) 275,   -- 271
      .assign "ov" (.var "sn"),   -- 272
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 273
      .jmp 271,   -- 274
      .br (.eq (.var "ov") (.lit 1)) 278,   -- 275
      .prim "vnode_release(w)",   -- 276
      .jmp 278,   -- 277
      .assign "w" (.var "c"),   -- 278
      .jmp 280,   -- 279
      .jmp 281,   -- 280
      .br (.ne (.var "r") (.lit 0)) 293,   -- 281
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 282
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 283
      .br (.ne (.var "sn") (.var "ov")) 288,   -- 284
      .assign "ov" (.var "sn"),   -- 285
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 286
      .jmp 284,   -- 287
      .br (.eq (.var "ov") (.lit 1)) 291,   -- 288
      .prim "vnode_release(cur)",   -- 289
      .jmp 291,   -- 290
      .jmp 347,   -- 291
      .jmp 293,   -- 292
      .choose "fol" (.lit 2),   -- 293
      .br (.ne (.var "fol") (.lit 0)) 336,   -- 294
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 295
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 318,   -- 296
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 297
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 298
      .br (.ne (.var "sn") (.var "ov")) 303,   -- 299
      .assign "ov" (.var "sn"),   -- 300
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 301
      .jmp 299,   -- 302
      .br (.eq (.var "ov") (.lit 1)) 306,   -- 303
      .prim "vnode_release(w)",   -- 304
      .jmp 306,   -- 305
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 306
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 307
      .br (.ne (.var "sn") (.var "ov")) 312,   -- 308
      .assign "ov" (.var "sn"),   -- 309
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 310
      .jmp 308,   -- 311
      .br (.eq (.var "ov") (.lit 1)) 315,   -- 312
      .prim "vnode_release(cur)",   -- 313
      .jmp 315,   -- 314
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 315
      .jmp 347,   -- 316
      .jmp 318,   -- 317
      .br (.lt (.lit 3) (.var "w")) 320,   -- 318
      .jmp 318,   -- 319
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 320
      .choose "wk" (.lit 2),   -- 321
      .br (.ne (.var "wk") (.lit 0)) 335,   -- 322
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 323
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 324
      .br (.ne (.var "sn") (.var "ov")) 329,   -- 325
      .assign "ov" (.var "sn"),   -- 326
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 327
      .jmp 325,   -- 328
      .br (.eq (.var "ov") (.lit 1)) 332,   -- 329
      .prim "vnode_release(cur)",   -- 330
      .jmp 332,   -- 331
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 332
      .assign "cur" (.var "root"),   -- 333
      .jmp 335,   -- 334
      .jmp 346,   -- 335
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 336
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 337
      .br (.ne (.var "sn") (.var "ov")) 342,   -- 338
      .assign "ov" (.var "sn"),   -- 339
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 340
      .jmp 338,   -- 341
      .br (.eq (.var "ov") (.lit 1)) 345,   -- 342
      .prim "vnode_release(cur)",   -- 343
      .jmp 345,   -- 344
      .assign "cur" (.var "w"),   -- 345
      .jmp 133,   -- 346
      .br .tt 368,   -- 347
      .choose "lnk" (.lit 4),   -- 348
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 349
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 354,   -- 350
      .choose "lnk" (.lit 4),   -- 351
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 352
      .jmp 350,   -- 353
      .assign "stk" (.var "sq"),   -- 354
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 358,   -- 355
      .jmp 368,   -- 356
      .jmp 358,   -- 357
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 358
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 359
      .br (.ne (.var "sn") (.var "ov")) 364,   -- 360
      .assign "ov" (.var "sn"),   -- 361
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 362
      .jmp 360,   -- 363
      .br (.eq (.var "ov") (.lit 1)) 367,   -- 364
      .prim "vnode_release(lnk)",   -- 365
      .jmp 367,   -- 366
      .jmp 347,   -- 367
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 368
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 369
      .br (.ne (.var "sn") (.var "ov")) 374,   -- 370
      .assign "ov" (.var "sn"),   -- 371
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 372
      .jmp 370,   -- 373
      .br (.eq (.var "ov") (.lit 1)) 377,   -- 374
      .prim "vnode_release(root)",   -- 375
      .jmp 377,   -- 376
      .jmp 379,   -- 377
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 378
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 379
      .assign "t_" (.lit 0),   -- 380
      .br (.eq (.var "r") (.lit 0)) 384,   -- 381
      .assign "hv" (.var "w"),   -- 382
      .jmp 384,   -- 383
      .assign "h_" (.lit 0),   -- 384
      .assign "h_" (.lit 0),   -- 385
      .assign "h_" (.lit 0),   -- 386
      .jmp 465,   -- 387
      .assign "op" (.lit 7),   -- 388
      .br (.eq (.var "hf") (.lit 0)) 400,   -- 389
      .choose "mf" (.lit 3),   -- 390
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 391
      .load "e" (Ref.at "fext" (.var "mf")),   -- 392
      .br (.ne (.var "e") (.lit 0)) 399,   -- 393
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 394
      .br (.eq (.var "ok") (.var "e")) 398,   -- 395
      .assign "hf" (.var "mf"),   -- 396
      .jmp 398,   -- 397
      .jmp 399,   -- 398
      .jmp 400,   -- 399
      .assign "h_" (.lit 0),   -- 400
      .assign "h_" (.lit 0),   -- 401
      .assign "h_" (.lit 0),   -- 402
      .assign "op" (.lit 6),   -- 403
      .br (.ne (.var "hf") (.lit 0)) 409,   -- 404
      .assign "f" (.var "hf"),   -- 405
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 406
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 407
      .jmp 409,   -- 408
      .assign "h_" (.lit 0),   -- 409
      .assign "h_" (.lit 0),   -- 410
      .assign "h_" (.lit 0),   -- 411
      .assign "cf" (.var "hf"),   -- 412
      .br (.eq (.var "cf") (.sym "NULL" 0)) 416,   -- 413
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 414
      .jmp 465,   -- 415
      .assign "op" (.lit 9),   -- 416
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 425,   -- 417
      .assign "f" (.var "hf"),   -- 418
      .load "x" (Ref.at "fv" (.var "f")),   -- 419
      .br (.ne (.var "x") (.sym "NULL" 0)) 423,   -- 420
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 421
      .jmp 423,   -- 422
      .assign "hv" (.var "x"),   -- 423
      .jmp 425,   -- 424
      .assign "h_" (.lit 0),   -- 425
      .assign "h_" (.lit 0),   -- 426
      .assign "h_" (.lit 0),   -- 427
      .assign "cv" (.var "hv"),   -- 428
      .br (.eq (.var "cv") (.sym "NULL" 0)) 432,   -- 429
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 430
      .jmp 434,   -- 431
      .assign "cr" (.lit 0),   -- 432
      .assign "g_" (.lit 0),   -- 433
      .assign "op" (.lit 8),   -- 434
      .br (.ne (.var "hf") (.lit 0)) 462,   -- 435
      .assign "f" (.var "hf"),   -- 436
      .assign "hf" (.lit 0),   -- 437
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 438
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 439
      .br (.ne (.var "sn") (.var "ov")) 444,   -- 440
      .assign "ov" (.var "sn"),   -- 441
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 442
      .jmp 440,   -- 443
      .br (.ne (.var "ov") (.lit 1)) 447,   -- 444
      .jmp 461,   -- 445
      .jmp 447,   -- 446
      .prim "file_release(f)",   -- 447
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 448
      .br (.ne (.var "x") (.sym "NULL" 0)) 460,   -- 449
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 450
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 451
      .br (.ne (.var "sn") (.var "ov")) 456,   -- 452
      .assign "ov" (.var "sn"),   -- 453
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 454
      .jmp 452,   -- 455
      .br (.eq (.var "ov") (.lit 1)) 459,   -- 456
      .prim "vnode_release(x)",   -- 457
      .jmp 459,   -- 458
      .jmp 460,   -- 459
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 460
      .jmp 462,   -- 461
      .assign "h_" (.lit 0),   -- 462
      .assign "h_" (.lit 0),   -- 463
      .assign "h_" (.lit 0),   -- 464
      .jmp 1185,   -- 465
      .choose "b" (.lit 2),   -- 466
      .br (.ne (.var "b") (.lit 0)) 769,   -- 467
      .assign "op" (.lit 13),   -- 468
      .assign "ls" (.var "hv"),   -- 469
      .assign "lk" (.lit 0),   -- 470
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 486,   -- 471
      .choose "root" (.lit 4),   -- 472
      .br (.ne (.var "root") (.lit 0)) 476,   -- 473
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 474
      .jmp 476,   -- 475
      .br (.ne (.var "root") (.sym "NULL" 0)) 485,   -- 476
      .br (.ne (.var "ls") (.sym "NULL" 0)) 481,   -- 477
      .assign "start" (.var "ls"),   -- 478
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 479
      .jmp 484,   -- 480
      .choose "start" (.lit 3),   -- 481
      .assign "start" (.add (.var "start") (.lit 1)),   -- 482
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 483
      .jmp 485,   -- 484
      .jmp 496,   -- 485
      .choose "m" (.lit 3),   -- 486
      .load "x" (Ref.at "mroot" (.var "m")),   -- 487
      .br (.ne (.var "x") (.sym "NULL" 0)) 491,   -- 488
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 489
      .jmp 491,   -- 490
      .assign "root" (.var "x"),   -- 491
      .br (.ne (.var "root") (.sym "NULL" 0)) 496,   -- 492
      .assign "start" (.var "root"),   -- 493
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 494
      .jmp 496,   -- 495
      .br (.ne (.var "root") (.sym "NULL" 0)) 759,   -- 496
      .assign "stk" (.lit 0),   -- 497
      .assign "cur" (.var "start"),   -- 498
      .assign "nl" (.lit 0),   -- 499
      .choose "wk" (.lit 2),   -- 500
      .br (.ne (.var "wk") (.lit 0)) 514,   -- 501
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 502
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 503
      .br (.ne (.var "sn") (.var "ov")) 508,   -- 504
      .assign "ov" (.var "sn"),   -- 505
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 506
      .jmp 504,   -- 507
      .br (.eq (.var "ov") (.lit 1)) 511,   -- 508
      .prim "vnode_release(cur)",   -- 509
      .jmp 511,   -- 510
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 511
      .assign "cur" (.var "root"),   -- 512
      .jmp 514,   -- 513
      .br .tt 728,   -- 514
      .choose "wk" (.lit 5),   -- 515
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 553,   -- 516
      .choose "lnk" (.lit 4),   -- 517
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 518
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 523,   -- 519
      .choose "lnk" (.lit 4),   -- 520
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 521
      .jmp 519,   -- 522
      .assign "stk" (.var "sq"),   -- 523
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 543,   -- 524
      .choose "nd" (.lit 2),   -- 525
      .br (.ne (.var "nd") (.lit 0)) 539,   -- 526
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 527
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 528
      .br (.ne (.var "sn") (.var "ov")) 533,   -- 529
      .assign "ov" (.var "sn"),   -- 530
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 531
      .jmp 529,   -- 532
      .br (.eq (.var "ov") (.lit 1)) 536,   -- 533
      .prim "vnode_release(cur)",   -- 534
      .jmp 536,   -- 535
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 536
      .jmp 728,   -- 537
      .jmp 542,   -- 538
      .assign "w" (.var "cur"),   -- 539
      .assign "r" (.lit 0),   -- 540
      .jmp 728,   -- 541
      .jmp 552,   -- 542
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 543
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 544
      .br (.ne (.var "sn") (.var "ov")) 549,   -- 545
      .assign "ov" (.var "sn"),   -- 546
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 547
      .jmp 545,   -- 548
      .br (.eq (.var "ov") (.lit 1)) 552,   -- 549
      .prim "vnode_release(lnk)",   -- 550
      .jmp 552,   -- 551
      .jmp 727,   -- 552
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 566,   -- 553
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 554
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 555
      .br (.ne (.var "sn") (.var "ov")) 560,   -- 556
      .assign "ov" (.var "sn"),   -- 557
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 558
      .jmp 556,   -- 559
      .br (.eq (.var "ov") (.lit 1)) 563,   -- 560
      .prim "vnode_release(cur)",   -- 561
      .jmp 563,   -- 562
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 563
      .jmp 728,   -- 564
      .jmp 566,   -- 565
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 579,   -- 566
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 567
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 568
      .br (.ne (.var "sn") (.var "ov")) 573,   -- 569
      .assign "ov" (.var "sn"),   -- 570
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 571
      .jmp 569,   -- 572
      .br (.eq (.var "ov") (.lit 1)) 576,   -- 573
      .prim "vnode_release(cur)",   -- 574
      .jmp 576,   -- 575
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 576
      .jmp 728,   -- 577
      .jmp 579,   -- 578
      .assign "dir" (.var "cur"),   -- 579
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 580
      .choose "sk" (.lit 4),   -- 581
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 595,   -- 582
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 583
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 584
      .br (.ne (.var "sn") (.var "ov")) 589,   -- 585
      .assign "ov" (.var "sn"),   -- 586
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 587
      .jmp 585,   -- 588
      .br (.eq (.var "ov") (.lit 1)) 592,   -- 589
      .prim "vnode_release(dir)",   -- 590
      .jmp 592,   -- 591
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 592
      .jmp 662,   -- 593
      .jmp 595,   -- 594
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 600,   -- 595
      .assign "w" (.var "dir"),   -- 596
      .assign "r" (.lit 0),   -- 597
      .jmp 662,   -- 598
      .jmp 600,   -- 599
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 624,   -- 600
      .choose "m" (.lit 3),   -- 601
      .br (.ne (.var "m") (.sym "NULL" 0)) 623,   -- 602
      .choose "x" (.lit 4),   -- 603
      .br (.ne (.var "x") (.sym "NULL" 0)) 607,   -- 604
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 605
      .jmp 607,   -- 606
      .assign "c" (.var "x"),   -- 607
      .br (.ne (.var "c") (.sym "NULL" 0)) 621,   -- 608
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 609
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 610
      .br (.ne (.var "sn") (.var "ov")) 615,   -- 611
      .assign "ov" (.var "sn"),   -- 612
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 613
      .jmp 611,   -- 614
      .br (.eq (.var "ov") (.lit 1)) 618,   -- 615
      .prim "vnode_release(dir)",   -- 616
      .jmp 618,   -- 617
      .assign "dir" (.var "c"),   -- 618
      .choose "m" (.lit 3),   -- 619
      .jmp 622,   -- 620
      .assign "m" (.sym "NULL" 0),   -- 621
      .jmp 602,   -- 622
      .jmp 624,   -- 623
      .choose "w" (.lit 4),   -- 624
      .br (.ne (.var "w") (.lit 0)) 629,   -- 625
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 626
      .assign "r" (.lit 0),   -- 627
      .jmp 630,   -- 628
      .assign "r" (.lit 1),   -- 629
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 630
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 631
      .br (.ne (.var "sn") (.var "ov")) 636,   -- 632
      .assign "ov" (.var "sn"),   -- 633
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 634
      .jmp 632,   -- 635
      .br (.eq (.var "ov") (.lit 1)) 639,   -- 636
      .prim "vnode_release(dir)",   -- 637
      .jmp 639,   -- 638
      .br (.ne (.var "r") (.lit 0)) 642,   -- 639
      .jmp 662,   -- 640
      .jmp 642,   -- 641
      .choose "m" (.lit 3),   -- 642
      .br (.ne (.var "m") (.sym "NULL" 0)) 662,   -- 643
      .choose "x" (.lit 4),   -- 644
      .br (.ne (.var "x") (.sym "NULL" 0)) 648,   -- 645
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 646
      .jmp 648,   -- 647
      .assign "c" (.var "x"),   -- 648
      .br (.ne (.var "c") (.sym "NULL" 0)) 661,   -- 649
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 650
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 651
      .br (.ne (.var "sn") (.var "ov")) 656,   -- 652
      .assign "ov" (.var "sn"),   -- 653
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 654
      .jmp 652,   -- 655
      .br (.eq (.var "ov") (.lit 1)) 659,   -- 656
      .prim "vnode_release(w)",   -- 657
      .jmp 659,   -- 658
      .assign "w" (.var "c"),   -- 659
      .jmp 661,   -- 660
      .jmp 662,   -- 661
      .br (.ne (.var "r") (.lit 0)) 674,   -- 662
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 663
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 664
      .br (.ne (.var "sn") (.var "ov")) 669,   -- 665
      .assign "ov" (.var "sn"),   -- 666
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 667
      .jmp 665,   -- 668
      .br (.eq (.var "ov") (.lit 1)) 672,   -- 669
      .prim "vnode_release(cur)",   -- 670
      .jmp 672,   -- 671
      .jmp 728,   -- 672
      .jmp 674,   -- 673
      .choose "fol" (.lit 2),   -- 674
      .br (.ne (.var "fol") (.lit 0)) 717,   -- 675
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 676
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 699,   -- 677
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 678
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 679
      .br (.ne (.var "sn") (.var "ov")) 684,   -- 680
      .assign "ov" (.var "sn"),   -- 681
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 682
      .jmp 680,   -- 683
      .br (.eq (.var "ov") (.lit 1)) 687,   -- 684
      .prim "vnode_release(w)",   -- 685
      .jmp 687,   -- 686
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 687
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 688
      .br (.ne (.var "sn") (.var "ov")) 693,   -- 689
      .assign "ov" (.var "sn"),   -- 690
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 691
      .jmp 689,   -- 692
      .br (.eq (.var "ov") (.lit 1)) 696,   -- 693
      .prim "vnode_release(cur)",   -- 694
      .jmp 696,   -- 695
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 696
      .jmp 728,   -- 697
      .jmp 699,   -- 698
      .br (.lt (.lit 3) (.var "w")) 701,   -- 699
      .jmp 699,   -- 700
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 701
      .choose "wk" (.lit 2),   -- 702
      .br (.ne (.var "wk") (.lit 0)) 716,   -- 703
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 704
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 705
      .br (.ne (.var "sn") (.var "ov")) 710,   -- 706
      .assign "ov" (.var "sn"),   -- 707
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 708
      .jmp 706,   -- 709
      .br (.eq (.var "ov") (.lit 1)) 713,   -- 710
      .prim "vnode_release(cur)",   -- 711
      .jmp 713,   -- 712
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 713
      .assign "cur" (.var "root"),   -- 714
      .jmp 716,   -- 715
      .jmp 727,   -- 716
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 717
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 718
      .br (.ne (.var "sn") (.var "ov")) 723,   -- 719
      .assign "ov" (.var "sn"),   -- 720
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 721
      .jmp 719,   -- 722
      .br (.eq (.var "ov") (.lit 1)) 726,   -- 723
      .prim "vnode_release(cur)",   -- 724
      .jmp 726,   -- 725
      .assign "cur" (.var "w"),   -- 726
      .jmp 514,   -- 727
      .br .tt 749,   -- 728
      .choose "lnk" (.lit 4),   -- 729
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 730
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 735,   -- 731
      .choose "lnk" (.lit 4),   -- 732
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 733
      .jmp 731,   -- 734
      .assign "stk" (.var "sq"),   -- 735
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 739,   -- 736
      .jmp 749,   -- 737
      .jmp 739,   -- 738
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 739
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 740
      .br (.ne (.var "sn") (.var "ov")) 745,   -- 741
      .assign "ov" (.var "sn"),   -- 742
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 743
      .jmp 741,   -- 744
      .br (.eq (.var "ov") (.lit 1)) 748,   -- 745
      .prim "vnode_release(lnk)",   -- 746
      .jmp 748,   -- 747
      .jmp 728,   -- 748
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 749
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 750
      .br (.ne (.var "sn") (.var "ov")) 755,   -- 751
      .assign "ov" (.var "sn"),   -- 752
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 753
      .jmp 751,   -- 754
      .br (.eq (.var "ov") (.lit 1)) 758,   -- 755
      .prim "vnode_release(root)",   -- 756
      .jmp 758,   -- 757
      .jmp 760,   -- 758
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 759
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 760
      .assign "t_" (.lit 0),   -- 761
      .br (.eq (.var "r") (.lit 0)) 765,   -- 762
      .assign "hv" (.var "w"),   -- 763
      .jmp 765,   -- 764
      .assign "h_" (.lit 0),   -- 765
      .assign "h_" (.lit 0),   -- 766
      .assign "h_" (.lit 0),   -- 767
      .jmp 1185,   -- 768
      .assign "g_" (.lit 0),   -- 769
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 773,   -- 770
      .assign "cr" (.lit 0),   -- 771
      .jmp 871,   -- 772
      .assign "op" (.lit 7),   -- 773
      .br (.eq (.var "hf") (.lit 0)) 785,   -- 774
      .choose "mf" (.lit 3),   -- 775
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 776
      .load "e" (Ref.at "fext" (.var "mf")),   -- 777
      .br (.ne (.var "e") (.lit 0)) 784,   -- 778
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 779
      .br (.eq (.var "ok") (.var "e")) 783,   -- 780
      .assign "hf" (.var "mf"),   -- 781
      .jmp 783,   -- 782
      .jmp 784,   -- 783
      .jmp 785,   -- 784
      .assign "h_" (.lit 0),   -- 785
      .assign "h_" (.lit 0),   -- 786
      .assign "h_" (.lit 0),   -- 787
      .assign "op" (.lit 6),   -- 788
      .br (.ne (.var "hf") (.lit 0)) 794,   -- 789
      .assign "f" (.var "hf"),   -- 790
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 791
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 792
      .jmp 794,   -- 793
      .assign "h_" (.lit 0),   -- 794
      .assign "h_" (.lit 0),   -- 795
      .assign "h_" (.lit 0),   -- 796
      .assign "cf" (.var "hf"),   -- 797
      .br (.eq (.var "cf") (.sym "NULL" 0)) 801,   -- 798
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 799
      .jmp 871,   -- 800
      .assign "cr" (.lit 0),   -- 801
      .assign "op" (.lit 9),   -- 802
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 811,   -- 803
      .assign "f" (.var "hf"),   -- 804
      .load "x" (Ref.at "fv" (.var "f")),   -- 805
      .br (.ne (.var "x") (.sym "NULL" 0)) 809,   -- 806
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 807
      .jmp 809,   -- 808
      .assign "hv" (.var "x"),   -- 809
      .jmp 811,   -- 810
      .assign "h_" (.lit 0),   -- 811
      .assign "h_" (.lit 0),   -- 812
      .assign "h_" (.lit 0),   -- 813
      .assign "cv" (.var "hv"),   -- 814
      .br (.eq (.var "cv") (.sym "NULL" 0)) 818,   -- 815
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 816
      .jmp 840,   -- 817
      .choose "d" (.lit 2),   -- 818
      .br (.eq (.var "d") (.lit 0)) 839,   -- 819
      .assign "op" (.lit 3),   -- 820
      .br (.ne (.var "hv") (.lit 0)) 834,   -- 821
      .assign "v" (.var "hv"),   -- 822
      .assign "hv" (.lit 0),   -- 823
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 824
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 825
      .br (.ne (.var "sn") (.var "ov")) 830,   -- 826
      .assign "ov" (.var "sn"),   -- 827
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 828
      .jmp 826,   -- 829
      .br (.eq (.var "ov") (.lit 1)) 833,   -- 830
      .prim "vnode_release(v)",   -- 831
      .jmp 833,   -- 832
      .jmp 834,   -- 833
      .assign "h_" (.lit 0),   -- 834
      .assign "h_" (.lit 0),   -- 835
      .assign "h_" (.lit 0),   -- 836
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 837
      .jmp 840,   -- 838
      .assign "g_" (.lit 0),   -- 839
      .assign "op" (.lit 8),   -- 840
      .br (.ne (.var "hf") (.lit 0)) 868,   -- 841
      .assign "f" (.var "hf"),   -- 842
      .assign "hf" (.lit 0),   -- 843
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 844
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 845
      .br (.ne (.var "sn") (.var "ov")) 850,   -- 846
      .assign "ov" (.var "sn"),   -- 847
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 848
      .jmp 846,   -- 849
      .br (.ne (.var "ov") (.lit 1)) 853,   -- 850
      .jmp 867,   -- 851
      .jmp 853,   -- 852
      .prim "file_release(f)",   -- 853
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 854
      .br (.ne (.var "x") (.sym "NULL" 0)) 866,   -- 855
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 856
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 857
      .br (.ne (.var "sn") (.var "ov")) 862,   -- 858
      .assign "ov" (.var "sn"),   -- 859
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 860
      .jmp 858,   -- 861
      .br (.eq (.var "ov") (.lit 1)) 865,   -- 862
      .prim "vnode_release(x)",   -- 863
      .jmp 865,   -- 864
      .jmp 866,   -- 865
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 866
      .jmp 868,   -- 867
      .assign "h_" (.lit 0),   -- 868
      .assign "h_" (.lit 0),   -- 869
      .assign "h_" (.lit 0),   -- 870
      .br (.eq (.var "cr") (.lit 0)) 1185,   -- 871
      .assign "op" (.lit 13),   -- 872
      .assign "ls" (.var "hv"),   -- 873
      .assign "lk" (.lit 0),   -- 874
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 890,   -- 875
      .choose "root" (.lit 4),   -- 876
      .br (.ne (.var "root") (.lit 0)) 880,   -- 877
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 878
      .jmp 880,   -- 879
      .br (.ne (.var "root") (.sym "NULL" 0)) 889,   -- 880
      .br (.ne (.var "ls") (.sym "NULL" 0)) 885,   -- 881
      .assign "start" (.var "ls"),   -- 882
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 883
      .jmp 888,   -- 884
      .choose "start" (.lit 3),   -- 885
      .assign "start" (.add (.var "start") (.lit 1)),   -- 886
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 887
      .jmp 889,   -- 888
      .jmp 900,   -- 889
      .choose "m" (.lit 3),   -- 890
      .load "x" (Ref.at "mroot" (.var "m")),   -- 891
      .br (.ne (.var "x") (.sym "NULL" 0)) 895,   -- 892
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 893
      .jmp 895,   -- 894
      .assign "root" (.var "x"),   -- 895
      .br (.ne (.var "root") (.sym "NULL" 0)) 900,   -- 896
      .assign "start" (.var "root"),   -- 897
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 898
      .jmp 900,   -- 899
      .br (.ne (.var "root") (.sym "NULL" 0)) 1163,   -- 900
      .assign "stk" (.lit 0),   -- 901
      .assign "cur" (.var "start"),   -- 902
      .assign "nl" (.lit 0),   -- 903
      .choose "wk" (.lit 2),   -- 904
      .br (.ne (.var "wk") (.lit 0)) 918,   -- 905
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 906
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 907
      .br (.ne (.var "sn") (.var "ov")) 912,   -- 908
      .assign "ov" (.var "sn"),   -- 909
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 910
      .jmp 908,   -- 911
      .br (.eq (.var "ov") (.lit 1)) 915,   -- 912
      .prim "vnode_release(cur)",   -- 913
      .jmp 915,   -- 914
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 915
      .assign "cur" (.var "root"),   -- 916
      .jmp 918,   -- 917
      .br .tt 1132,   -- 918
      .choose "wk" (.lit 5),   -- 919
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 957,   -- 920
      .choose "lnk" (.lit 4),   -- 921
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 922
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 927,   -- 923
      .choose "lnk" (.lit 4),   -- 924
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 925
      .jmp 923,   -- 926
      .assign "stk" (.var "sq"),   -- 927
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 947,   -- 928
      .choose "nd" (.lit 2),   -- 929
      .br (.ne (.var "nd") (.lit 0)) 943,   -- 930
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 931
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 932
      .br (.ne (.var "sn") (.var "ov")) 937,   -- 933
      .assign "ov" (.var "sn"),   -- 934
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 935
      .jmp 933,   -- 936
      .br (.eq (.var "ov") (.lit 1)) 940,   -- 937
      .prim "vnode_release(cur)",   -- 938
      .jmp 940,   -- 939
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 940
      .jmp 1132,   -- 941
      .jmp 946,   -- 942
      .assign "w" (.var "cur"),   -- 943
      .assign "r" (.lit 0),   -- 944
      .jmp 1132,   -- 945
      .jmp 956,   -- 946
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 947
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 948
      .br (.ne (.var "sn") (.var "ov")) 953,   -- 949
      .assign "ov" (.var "sn"),   -- 950
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 951
      .jmp 949,   -- 952
      .br (.eq (.var "ov") (.lit 1)) 956,   -- 953
      .prim "vnode_release(lnk)",   -- 954
      .jmp 956,   -- 955
      .jmp 1131,   -- 956
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 970,   -- 957
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 958
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 959
      .br (.ne (.var "sn") (.var "ov")) 964,   -- 960
      .assign "ov" (.var "sn"),   -- 961
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 962
      .jmp 960,   -- 963
      .br (.eq (.var "ov") (.lit 1)) 967,   -- 964
      .prim "vnode_release(cur)",   -- 965
      .jmp 967,   -- 966
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 967
      .jmp 1132,   -- 968
      .jmp 970,   -- 969
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 983,   -- 970
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 971
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 972
      .br (.ne (.var "sn") (.var "ov")) 977,   -- 973
      .assign "ov" (.var "sn"),   -- 974
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 975
      .jmp 973,   -- 976
      .br (.eq (.var "ov") (.lit 1)) 980,   -- 977
      .prim "vnode_release(cur)",   -- 978
      .jmp 980,   -- 979
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 980
      .jmp 1132,   -- 981
      .jmp 983,   -- 982
      .assign "dir" (.var "cur"),   -- 983
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 984
      .choose "sk" (.lit 4),   -- 985
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 999,   -- 986
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 987
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 988
      .br (.ne (.var "sn") (.var "ov")) 993,   -- 989
      .assign "ov" (.var "sn"),   -- 990
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 991
      .jmp 989,   -- 992
      .br (.eq (.var "ov") (.lit 1)) 996,   -- 993
      .prim "vnode_release(dir)",   -- 994
      .jmp 996,   -- 995
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 996
      .jmp 1066,   -- 997
      .jmp 999,   -- 998
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 1004,   -- 999
      .assign "w" (.var "dir"),   -- 1000
      .assign "r" (.lit 0),   -- 1001
      .jmp 1066,   -- 1002
      .jmp 1004,   -- 1003
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 1028,   -- 1004
      .choose "m" (.lit 3),   -- 1005
      .br (.ne (.var "m") (.sym "NULL" 0)) 1027,   -- 1006
      .choose "x" (.lit 4),   -- 1007
      .br (.ne (.var "x") (.sym "NULL" 0)) 1011,   -- 1008
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1009
      .jmp 1011,   -- 1010
      .assign "c" (.var "x"),   -- 1011
      .br (.ne (.var "c") (.sym "NULL" 0)) 1025,   -- 1012
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1013
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1014
      .br (.ne (.var "sn") (.var "ov")) 1019,   -- 1015
      .assign "ov" (.var "sn"),   -- 1016
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1017
      .jmp 1015,   -- 1018
      .br (.eq (.var "ov") (.lit 1)) 1022,   -- 1019
      .prim "vnode_release(dir)",   -- 1020
      .jmp 1022,   -- 1021
      .assign "dir" (.var "c"),   -- 1022
      .choose "m" (.lit 3),   -- 1023
      .jmp 1026,   -- 1024
      .assign "m" (.sym "NULL" 0),   -- 1025
      .jmp 1006,   -- 1026
      .jmp 1028,   -- 1027
      .choose "w" (.lit 4),   -- 1028
      .br (.ne (.var "w") (.lit 0)) 1033,   -- 1029
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 1030
      .assign "r" (.lit 0),   -- 1031
      .jmp 1034,   -- 1032
      .assign "r" (.lit 1),   -- 1033
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1034
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1035
      .br (.ne (.var "sn") (.var "ov")) 1040,   -- 1036
      .assign "ov" (.var "sn"),   -- 1037
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1038
      .jmp 1036,   -- 1039
      .br (.eq (.var "ov") (.lit 1)) 1043,   -- 1040
      .prim "vnode_release(dir)",   -- 1041
      .jmp 1043,   -- 1042
      .br (.ne (.var "r") (.lit 0)) 1046,   -- 1043
      .jmp 1066,   -- 1044
      .jmp 1046,   -- 1045
      .choose "m" (.lit 3),   -- 1046
      .br (.ne (.var "m") (.sym "NULL" 0)) 1066,   -- 1047
      .choose "x" (.lit 4),   -- 1048
      .br (.ne (.var "x") (.sym "NULL" 0)) 1052,   -- 1049
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1050
      .jmp 1052,   -- 1051
      .assign "c" (.var "x"),   -- 1052
      .br (.ne (.var "c") (.sym "NULL" 0)) 1065,   -- 1053
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1054
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1055
      .br (.ne (.var "sn") (.var "ov")) 1060,   -- 1056
      .assign "ov" (.var "sn"),   -- 1057
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1058
      .jmp 1056,   -- 1059
      .br (.eq (.var "ov") (.lit 1)) 1063,   -- 1060
      .prim "vnode_release(w)",   -- 1061
      .jmp 1063,   -- 1062
      .assign "w" (.var "c"),   -- 1063
      .jmp 1065,   -- 1064
      .jmp 1066,   -- 1065
      .br (.ne (.var "r") (.lit 0)) 1078,   -- 1066
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1067
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1068
      .br (.ne (.var "sn") (.var "ov")) 1073,   -- 1069
      .assign "ov" (.var "sn"),   -- 1070
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1071
      .jmp 1069,   -- 1072
      .br (.eq (.var "ov") (.lit 1)) 1076,   -- 1073
      .prim "vnode_release(cur)",   -- 1074
      .jmp 1076,   -- 1075
      .jmp 1132,   -- 1076
      .jmp 1078,   -- 1077
      .choose "fol" (.lit 2),   -- 1078
      .br (.ne (.var "fol") (.lit 0)) 1121,   -- 1079
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 1080
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 1103,   -- 1081
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1082
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1083
      .br (.ne (.var "sn") (.var "ov")) 1088,   -- 1084
      .assign "ov" (.var "sn"),   -- 1085
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1086
      .jmp 1084,   -- 1087
      .br (.eq (.var "ov") (.lit 1)) 1091,   -- 1088
      .prim "vnode_release(w)",   -- 1089
      .jmp 1091,   -- 1090
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1091
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1092
      .br (.ne (.var "sn") (.var "ov")) 1097,   -- 1093
      .assign "ov" (.var "sn"),   -- 1094
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1095
      .jmp 1093,   -- 1096
      .br (.eq (.var "ov") (.lit 1)) 1100,   -- 1097
      .prim "vnode_release(cur)",   -- 1098
      .jmp 1100,   -- 1099
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 1100
      .jmp 1132,   -- 1101
      .jmp 1103,   -- 1102
      .br (.lt (.lit 3) (.var "w")) 1105,   -- 1103
      .jmp 1103,   -- 1104
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 1105
      .choose "wk" (.lit 2),   -- 1106
      .br (.ne (.var "wk") (.lit 0)) 1120,   -- 1107
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1108
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1109
      .br (.ne (.var "sn") (.var "ov")) 1114,   -- 1110
      .assign "ov" (.var "sn"),   -- 1111
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1112
      .jmp 1110,   -- 1113
      .br (.eq (.var "ov") (.lit 1)) 1117,   -- 1114
      .prim "vnode_release(cur)",   -- 1115
      .jmp 1117,   -- 1116
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1117
      .assign "cur" (.var "root"),   -- 1118
      .jmp 1120,   -- 1119
      .jmp 1131,   -- 1120
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1121
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1122
      .br (.ne (.var "sn") (.var "ov")) 1127,   -- 1123
      .assign "ov" (.var "sn"),   -- 1124
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1125
      .jmp 1123,   -- 1126
      .br (.eq (.var "ov") (.lit 1)) 1130,   -- 1127
      .prim "vnode_release(cur)",   -- 1128
      .jmp 1130,   -- 1129
      .assign "cur" (.var "w"),   -- 1130
      .jmp 918,   -- 1131
      .br .tt 1153,   -- 1132
      .choose "lnk" (.lit 4),   -- 1133
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1134
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 1139,   -- 1135
      .choose "lnk" (.lit 4),   -- 1136
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1137
      .jmp 1135,   -- 1138
      .assign "stk" (.var "sq"),   -- 1139
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 1143,   -- 1140
      .jmp 1153,   -- 1141
      .jmp 1143,   -- 1142
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 1143
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1144
      .br (.ne (.var "sn") (.var "ov")) 1149,   -- 1145
      .assign "ov" (.var "sn"),   -- 1146
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1147
      .jmp 1145,   -- 1148
      .br (.eq (.var "ov") (.lit 1)) 1152,   -- 1149
      .prim "vnode_release(lnk)",   -- 1150
      .jmp 1152,   -- 1151
      .jmp 1132,   -- 1152
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1153
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1154
      .br (.ne (.var "sn") (.var "ov")) 1159,   -- 1155
      .assign "ov" (.var "sn"),   -- 1156
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1157
      .jmp 1155,   -- 1158
      .br (.eq (.var "ov") (.lit 1)) 1162,   -- 1159
      .prim "vnode_release(root)",   -- 1160
      .jmp 1162,   -- 1161
      .jmp 1164,   -- 1162
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1163
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1164
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1178,   -- 1165
      .assign "v" (.var "hv"),   -- 1166
      .assign "hv" (.lit 0),   -- 1167
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1168
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1169
      .br (.ne (.var "sn") (.var "ov")) 1174,   -- 1170
      .assign "ov" (.var "sn"),   -- 1171
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1172
      .jmp 1170,   -- 1173
      .br (.eq (.var "ov") (.lit 1)) 1177,   -- 1174
      .prim "vnode_release(v)",   -- 1175
      .jmp 1177,   -- 1176
      .jmp 1178,   -- 1177
      .br (.eq (.var "r") (.lit 0)) 1181,   -- 1178
      .assign "hv" (.var "w"),   -- 1179
      .jmp 1181,   -- 1180
      .assign "h_" (.lit 0),   -- 1181
      .assign "h_" (.lit 0),   -- 1182
      .assign "h_" (.lit 0),   -- 1183
      .jmp 1185,   -- 1184
      .assign "cv" (.var "hv"),   -- 1185
      .br (.ne (.var "cv") (.sym "NULL" 0)) 1206,   -- 1186
      .choose "cr" (.lit 18446744073709551616),   -- 1187
      .assign "op" (.lit 3),   -- 1188
      .br (.ne (.var "hv") (.lit 0)) 1202,   -- 1189
      .assign "v" (.var "hv"),   -- 1190
      .assign "hv" (.lit 0),   -- 1191
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1192
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1193
      .br (.ne (.var "sn") (.var "ov")) 1198,   -- 1194
      .assign "ov" (.var "sn"),   -- 1195
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1196
      .jmp 1194,   -- 1197
      .br (.eq (.var "ov") (.lit 1)) 1201,   -- 1198
      .prim "vnode_release(v)",   -- 1199
      .jmp 1201,   -- 1200
      .jmp 1202,   -- 1201
      .assign "h_" (.lit 0),   -- 1202
      .assign "h_" (.lit 0),   -- 1203
      .assign "h_" (.lit 0),   -- 1204
      .jmp 1206,   -- 1205
      .jmp 5595,   -- 1206
      .br (.eq (.var "kind") (.lit 1)) 2404,   -- 1207
      .choose "cok" (.lit 2),   -- 1208
      .br (.eq (.var "cok") (.lit 0)) 1212,   -- 1209
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1210
      .jmp 2403,   -- 1211
      .choose "ce" (.lit 2),   -- 1212
      .choose "a" (.lit 2),   -- 1213
      .br (.and (.ne (.var "ce") (.lit 0)) (.and (.ne (.var "a") (.lit 0)) (.ne (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)))) 1277,   -- 1214
      .assign "op" (.lit 7),   -- 1215
      .br (.eq (.var "hf") (.lit 0)) 1227,   -- 1216
      .choose "mf" (.lit 3),   -- 1217
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1218
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1219
      .br (.ne (.var "e") (.lit 0)) 1226,   -- 1220
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1221
      .br (.eq (.var "ok") (.var "e")) 1225,   -- 1222
      .assign "hf" (.var "mf"),   -- 1223
      .jmp 1225,   -- 1224
      .jmp 1226,   -- 1225
      .jmp 1227,   -- 1226
      .assign "h_" (.lit 0),   -- 1227
      .assign "h_" (.lit 0),   -- 1228
      .assign "h_" (.lit 0),   -- 1229
      .assign "op" (.lit 6),   -- 1230
      .br (.ne (.var "hf") (.lit 0)) 1236,   -- 1231
      .assign "f" (.var "hf"),   -- 1232
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1233
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1234
      .jmp 1236,   -- 1235
      .assign "h_" (.lit 0),   -- 1236
      .assign "h_" (.lit 0),   -- 1237
      .assign "h_" (.lit 0),   -- 1238
      .assign "cf" (.var "hf"),   -- 1239
      .br (.eq (.var "cf") (.sym "NULL" 0)) 1243,   -- 1240
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1241
      .jmp 1276,   -- 1242
      .choose "fr" (.lit 18446744073709551616),   -- 1243
      .assign "cr" (.var "fr"),   -- 1244
      .assign "op" (.lit 8),   -- 1245
      .br (.ne (.var "hf") (.lit 0)) 1273,   -- 1246
      .assign "f" (.var "hf"),   -- 1247
      .assign "hf" (.lit 0),   -- 1248
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 1249
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1250
      .br (.ne (.var "sn") (.var "ov")) 1255,   -- 1251
      .assign "ov" (.var "sn"),   -- 1252
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1253
      .jmp 1251,   -- 1254
      .br (.ne (.var "ov") (.lit 1)) 1258,   -- 1255
      .jmp 1272,   -- 1256
      .jmp 1258,   -- 1257
      .prim "file_release(f)",   -- 1258
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 1259
      .br (.ne (.var "x") (.sym "NULL" 0)) 1271,   -- 1260
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 1261
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1262
      .br (.ne (.var "sn") (.var "ov")) 1267,   -- 1263
      .assign "ov" (.var "sn"),   -- 1264
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1265
      .jmp 1263,   -- 1266
      .br (.eq (.var "ov") (.lit 1)) 1270,   -- 1267
      .prim "vnode_release(x)",   -- 1268
      .jmp 1270,   -- 1269
      .jmp 1271,   -- 1270
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 1271
      .jmp 1273,   -- 1272
      .assign "h_" (.lit 0),   -- 1273
      .assign "h_" (.lit 0),   -- 1274
      .assign "h_" (.lit 0),   -- 1275
      .jmp 2403,   -- 1276
      .choose "ce" (.lit 2),   -- 1277
      .br (.ne (.var "ce") (.lit 0)) 1663,   -- 1278
      .choose "a" (.lit 2),   -- 1279
      .br (.eq (.var "a") (.lit 0)) 1283,   -- 1280
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1281
      .jmp 1662,   -- 1282
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1585,   -- 1283
      .assign "op" (.lit 13),   -- 1284
      .assign "ls" (.var "hv"),   -- 1285
      .assign "lk" (.lit 0),   -- 1286
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 1302,   -- 1287
      .choose "root" (.lit 4),   -- 1288
      .br (.ne (.var "root") (.lit 0)) 1292,   -- 1289
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1290
      .jmp 1292,   -- 1291
      .br (.ne (.var "root") (.sym "NULL" 0)) 1301,   -- 1292
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1297,   -- 1293
      .assign "start" (.var "ls"),   -- 1294
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1295
      .jmp 1300,   -- 1296
      .choose "start" (.lit 3),   -- 1297
      .assign "start" (.add (.var "start") (.lit 1)),   -- 1298
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1299
      .jmp 1301,   -- 1300
      .jmp 1312,   -- 1301
      .choose "m" (.lit 3),   -- 1302
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1303
      .br (.ne (.var "x") (.sym "NULL" 0)) 1307,   -- 1304
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1305
      .jmp 1307,   -- 1306
      .assign "root" (.var "x"),   -- 1307
      .br (.ne (.var "root") (.sym "NULL" 0)) 1312,   -- 1308
      .assign "start" (.var "root"),   -- 1309
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1310
      .jmp 1312,   -- 1311
      .br (.ne (.var "root") (.sym "NULL" 0)) 1575,   -- 1312
      .assign "stk" (.lit 0),   -- 1313
      .assign "cur" (.var "start"),   -- 1314
      .assign "nl" (.lit 0),   -- 1315
      .choose "wk" (.lit 2),   -- 1316
      .br (.ne (.var "wk") (.lit 0)) 1330,   -- 1317
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1318
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1319
      .br (.ne (.var "sn") (.var "ov")) 1324,   -- 1320
      .assign "ov" (.var "sn"),   -- 1321
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1322
      .jmp 1320,   -- 1323
      .br (.eq (.var "ov") (.lit 1)) 1327,   -- 1324
      .prim "vnode_release(cur)",   -- 1325
      .jmp 1327,   -- 1326
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1327
      .assign "cur" (.var "root"),   -- 1328
      .jmp 1330,   -- 1329
      .br .tt 1544,   -- 1330
      .choose "wk" (.lit 5),   -- 1331
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 1369,   -- 1332
      .choose "lnk" (.lit 4),   -- 1333
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1334
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 1339,   -- 1335
      .choose "lnk" (.lit 4),   -- 1336
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1337
      .jmp 1335,   -- 1338
      .assign "stk" (.var "sq"),   -- 1339
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 1359,   -- 1340
      .choose "nd" (.lit 2),   -- 1341
      .br (.ne (.var "nd") (.lit 0)) 1355,   -- 1342
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1343
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1344
      .br (.ne (.var "sn") (.var "ov")) 1349,   -- 1345
      .assign "ov" (.var "sn"),   -- 1346
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1347
      .jmp 1345,   -- 1348
      .br (.eq (.var "ov") (.lit 1)) 1352,   -- 1349
      .prim "vnode_release(cur)",   -- 1350
      .jmp 1352,   -- 1351
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1352
      .jmp 1544,   -- 1353
      .jmp 1358,   -- 1354
      .assign "w" (.var "cur"),   -- 1355
      .assign "r" (.lit 0),   -- 1356
      .jmp 1544,   -- 1357
      .jmp 1368,   -- 1358
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 1359
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1360
      .br (.ne (.var "sn") (.var "ov")) 1365,   -- 1361
      .assign "ov" (.var "sn"),   -- 1362
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1363
      .jmp 1361,   -- 1364
      .br (.eq (.var "ov") (.lit 1)) 1368,   -- 1365
      .prim "vnode_release(lnk)",   -- 1366
      .jmp 1368,   -- 1367
      .jmp 1543,   -- 1368
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 1382,   -- 1369
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1370
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1371
      .br (.ne (.var "sn") (.var "ov")) 1376,   -- 1372
      .assign "ov" (.var "sn"),   -- 1373
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1374
      .jmp 1372,   -- 1375
      .br (.eq (.var "ov") (.lit 1)) 1379,   -- 1376
      .prim "vnode_release(cur)",   -- 1377
      .jmp 1379,   -- 1378
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 1379
      .jmp 1544,   -- 1380
      .jmp 1382,   -- 1381
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 1395,   -- 1382
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1383
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1384
      .br (.ne (.var "sn") (.var "ov")) 1389,   -- 1385
      .assign "ov" (.var "sn"),   -- 1386
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1387
      .jmp 1385,   -- 1388
      .br (.eq (.var "ov") (.lit 1)) 1392,   -- 1389
      .prim "vnode_release(cur)",   -- 1390
      .jmp 1392,   -- 1391
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1392
      .jmp 1544,   -- 1393
      .jmp 1395,   -- 1394
      .assign "dir" (.var "cur"),   -- 1395
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 1396
      .choose "sk" (.lit 4),   -- 1397
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 1411,   -- 1398
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1399
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1400
      .br (.ne (.var "sn") (.var "ov")) 1405,   -- 1401
      .assign "ov" (.var "sn"),   -- 1402
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1403
      .jmp 1401,   -- 1404
      .br (.eq (.var "ov") (.lit 1)) 1408,   -- 1405
      .prim "vnode_release(dir)",   -- 1406
      .jmp 1408,   -- 1407
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1408
      .jmp 1478,   -- 1409
      .jmp 1411,   -- 1410
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 1416,   -- 1411
      .assign "w" (.var "dir"),   -- 1412
      .assign "r" (.lit 0),   -- 1413
      .jmp 1478,   -- 1414
      .jmp 1416,   -- 1415
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 1440,   -- 1416
      .choose "m" (.lit 3),   -- 1417
      .br (.ne (.var "m") (.sym "NULL" 0)) 1439,   -- 1418
      .choose "x" (.lit 4),   -- 1419
      .br (.ne (.var "x") (.sym "NULL" 0)) 1423,   -- 1420
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1421
      .jmp 1423,   -- 1422
      .assign "c" (.var "x"),   -- 1423
      .br (.ne (.var "c") (.sym "NULL" 0)) 1437,   -- 1424
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1425
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1426
      .br (.ne (.var "sn") (.var "ov")) 1431,   -- 1427
      .assign "ov" (.var "sn"),   -- 1428
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1429
      .jmp 1427,   -- 1430
      .br (.eq (.var "ov") (.lit 1)) 1434,   -- 1431
      .prim "vnode_release(dir)",   -- 1432
      .jmp 1434,   -- 1433
      .assign "dir" (.var "c"),   -- 1434
      .choose "m" (.lit 3),   -- 1435
      .jmp 1438,   -- 1436
      .assign "m" (.sym "NULL" 0),   -- 1437
      .jmp 1418,   -- 1438
      .jmp 1440,   -- 1439
      .choose "w" (.lit 4),   -- 1440
      .br (.ne (.var "w") (.lit 0)) 1445,   -- 1441
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 1442
      .assign "r" (.lit 0),   -- 1443
      .jmp 1446,   -- 1444
      .assign "r" (.lit 1),   -- 1445
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1446
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1447
      .br (.ne (.var "sn") (.var "ov")) 1452,   -- 1448
      .assign "ov" (.var "sn"),   -- 1449
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1450
      .jmp 1448,   -- 1451
      .br (.eq (.var "ov") (.lit 1)) 1455,   -- 1452
      .prim "vnode_release(dir)",   -- 1453
      .jmp 1455,   -- 1454
      .br (.ne (.var "r") (.lit 0)) 1458,   -- 1455
      .jmp 1478,   -- 1456
      .jmp 1458,   -- 1457
      .choose "m" (.lit 3),   -- 1458
      .br (.ne (.var "m") (.sym "NULL" 0)) 1478,   -- 1459
      .choose "x" (.lit 4),   -- 1460
      .br (.ne (.var "x") (.sym "NULL" 0)) 1464,   -- 1461
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1462
      .jmp 1464,   -- 1463
      .assign "c" (.var "x"),   -- 1464
      .br (.ne (.var "c") (.sym "NULL" 0)) 1477,   -- 1465
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1466
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1467
      .br (.ne (.var "sn") (.var "ov")) 1472,   -- 1468
      .assign "ov" (.var "sn"),   -- 1469
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1470
      .jmp 1468,   -- 1471
      .br (.eq (.var "ov") (.lit 1)) 1475,   -- 1472
      .prim "vnode_release(w)",   -- 1473
      .jmp 1475,   -- 1474
      .assign "w" (.var "c"),   -- 1475
      .jmp 1477,   -- 1476
      .jmp 1478,   -- 1477
      .br (.ne (.var "r") (.lit 0)) 1490,   -- 1478
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1479
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1480
      .br (.ne (.var "sn") (.var "ov")) 1485,   -- 1481
      .assign "ov" (.var "sn"),   -- 1482
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1483
      .jmp 1481,   -- 1484
      .br (.eq (.var "ov") (.lit 1)) 1488,   -- 1485
      .prim "vnode_release(cur)",   -- 1486
      .jmp 1488,   -- 1487
      .jmp 1544,   -- 1488
      .jmp 1490,   -- 1489
      .choose "fol" (.lit 2),   -- 1490
      .br (.ne (.var "fol") (.lit 0)) 1533,   -- 1491
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 1492
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 1515,   -- 1493
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1494
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1495
      .br (.ne (.var "sn") (.var "ov")) 1500,   -- 1496
      .assign "ov" (.var "sn"),   -- 1497
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1498
      .jmp 1496,   -- 1499
      .br (.eq (.var "ov") (.lit 1)) 1503,   -- 1500
      .prim "vnode_release(w)",   -- 1501
      .jmp 1503,   -- 1502
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1503
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1504
      .br (.ne (.var "sn") (.var "ov")) 1509,   -- 1505
      .assign "ov" (.var "sn"),   -- 1506
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1507
      .jmp 1505,   -- 1508
      .br (.eq (.var "ov") (.lit 1)) 1512,   -- 1509
      .prim "vnode_release(cur)",   -- 1510
      .jmp 1512,   -- 1511
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 1512
      .jmp 1544,   -- 1513
      .jmp 1515,   -- 1514
      .br (.lt (.lit 3) (.var "w")) 1517,   -- 1515
      .jmp 1515,   -- 1516
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 1517
      .choose "wk" (.lit 2),   -- 1518
      .br (.ne (.var "wk") (.lit 0)) 1532,   -- 1519
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1520
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1521
      .br (.ne (.var "sn") (.var "ov")) 1526,   -- 1522
      .assign "ov" (.var "sn"),   -- 1523
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1524
      .jmp 1522,   -- 1525
      .br (.eq (.var "ov") (.lit 1)) 1529,   -- 1526
      .prim "vnode_release(cur)",   -- 1527
      .jmp 1529,   -- 1528
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1529
      .assign "cur" (.var "root"),   -- 1530
      .jmp 1532,   -- 1531
      .jmp 1543,   -- 1532
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1533
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1534
      .br (.ne (.var "sn") (.var "ov")) 1539,   -- 1535
      .assign "ov" (.var "sn"),   -- 1536
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1537
      .jmp 1535,   -- 1538
      .br (.eq (.var "ov") (.lit 1)) 1542,   -- 1539
      .prim "vnode_release(cur)",   -- 1540
      .jmp 1542,   -- 1541
      .assign "cur" (.var "w"),   -- 1542
      .jmp 1330,   -- 1543
      .br .tt 1565,   -- 1544
      .choose "lnk" (.lit 4),   -- 1545
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1546
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 1551,   -- 1547
      .choose "lnk" (.lit 4),   -- 1548
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1549
      .jmp 1547,   -- 1550
      .assign "stk" (.var "sq"),   -- 1551
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 1555,   -- 1552
      .jmp 1565,   -- 1553
      .jmp 1555,   -- 1554
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 1555
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1556
      .br (.ne (.var "sn") (.var "ov")) 1561,   -- 1557
      .assign "ov" (.var "sn"),   -- 1558
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1559
      .jmp 1557,   -- 1560
      .br (.eq (.var "ov") (.lit 1)) 1564,   -- 1561
      .prim "vnode_release(lnk)",   -- 1562
      .jmp 1564,   -- 1563
      .jmp 1544,   -- 1564
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1565
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1566
      .br (.ne (.var "sn") (.var "ov")) 1571,   -- 1567
      .assign "ov" (.var "sn"),   -- 1568
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1569
      .jmp 1567,   -- 1570
      .br (.eq (.var "ov") (.lit 1)) 1574,   -- 1571
      .prim "vnode_release(root)",   -- 1572
      .jmp 1574,   -- 1573
      .jmp 1576,   -- 1574
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1575
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1576
      .assign "t_" (.lit 0),   -- 1577
      .br (.eq (.var "r") (.lit 0)) 1581,   -- 1578
      .assign "hv" (.var "w"),   -- 1579
      .jmp 1581,   -- 1580
      .assign "h_" (.lit 0),   -- 1581
      .assign "h_" (.lit 0),   -- 1582
      .assign "h_" (.lit 0),   -- 1583
      .jmp 1662,   -- 1584
      .assign "op" (.lit 7),   -- 1585
      .br (.eq (.var "hf") (.lit 0)) 1597,   -- 1586
      .choose "mf" (.lit 3),   -- 1587
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1588
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1589
      .br (.ne (.var "e") (.lit 0)) 1596,   -- 1590
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1591
      .br (.eq (.var "ok") (.var "e")) 1595,   -- 1592
      .assign "hf" (.var "mf"),   -- 1593
      .jmp 1595,   -- 1594
      .jmp 1596,   -- 1595
      .jmp 1597,   -- 1596
      .assign "h_" (.lit 0),   -- 1597
      .assign "h_" (.lit 0),   -- 1598
      .assign "h_" (.lit 0),   -- 1599
      .assign "op" (.lit 6),   -- 1600
      .br (.ne (.var "hf") (.lit 0)) 1606,   -- 1601
      .assign "f" (.var "hf"),   -- 1602
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1603
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1604
      .jmp 1606,   -- 1605
      .assign "h_" (.lit 0),   -- 1606
      .assign "h_" (.lit 0),   -- 1607
      .assign "h_" (.lit 0),   -- 1608
      .assign "cf" (.var "hf"),   -- 1609
      .br (.eq (.var "cf") (.sym "NULL" 0)) 1613,   -- 1610
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1611
      .jmp 1662,   -- 1612
      .assign "op" (.lit 9),   -- 1613
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 1622,   -- 1614
      .assign "f" (.var "hf"),   -- 1615
      .load "x" (Ref.at "fv" (.var "f")),   -- 1616
      .br (.ne (.var "x") (.sym "NULL" 0)) 1620,   -- 1617
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1618
      .jmp 1620,   -- 1619
      .assign "hv" (.var "x"),   -- 1620
      .jmp 1622,   -- 1621
      .assign "h_" (.lit 0),   -- 1622
      .assign "h_" (.lit 0),   -- 1623
      .assign "h_" (.lit 0),   -- 1624
      .assign "cv" (.var "hv"),   -- 1625
      .br (.eq (.var "cv") (.sym "NULL" 0)) 1629,   -- 1626
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 1627
      .jmp 1631,   -- 1628
      .assign "cr" (.lit 0),   -- 1629
      .assign "g_" (.lit 0),   -- 1630
      .assign "op" (.lit 8),   -- 1631
      .br (.ne (.var "hf") (.lit 0)) 1659,   -- 1632
      .assign "f" (.var "hf"),   -- 1633
      .assign "hf" (.lit 0),   -- 1634
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 1635
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1636
      .br (.ne (.var "sn") (.var "ov")) 1641,   -- 1637
      .assign "ov" (.var "sn"),   -- 1638
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1639
      .jmp 1637,   -- 1640
      .br (.ne (.var "ov") (.lit 1)) 1644,   -- 1641
      .jmp 1658,   -- 1642
      .jmp 1644,   -- 1643
      .prim "file_release(f)",   -- 1644
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 1645
      .br (.ne (.var "x") (.sym "NULL" 0)) 1657,   -- 1646
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 1647
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1648
      .br (.ne (.var "sn") (.var "ov")) 1653,   -- 1649
      .assign "ov" (.var "sn"),   -- 1650
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1651
      .jmp 1649,   -- 1652
      .br (.eq (.var "ov") (.lit 1)) 1656,   -- 1653
      .prim "vnode_release(x)",   -- 1654
      .jmp 1656,   -- 1655
      .jmp 1657,   -- 1656
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 1657
      .jmp 1659,   -- 1658
      .assign "h_" (.lit 0),   -- 1659
      .assign "h_" (.lit 0),   -- 1660
      .assign "h_" (.lit 0),   -- 1661
      .jmp 2382,   -- 1662
      .choose "b" (.lit 2),   -- 1663
      .br (.ne (.var "b") (.lit 0)) 1966,   -- 1664
      .assign "op" (.lit 13),   -- 1665
      .assign "ls" (.var "hv"),   -- 1666
      .assign "lk" (.lit 0),   -- 1667
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 1683,   -- 1668
      .choose "root" (.lit 4),   -- 1669
      .br (.ne (.var "root") (.lit 0)) 1673,   -- 1670
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1671
      .jmp 1673,   -- 1672
      .br (.ne (.var "root") (.sym "NULL" 0)) 1682,   -- 1673
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1678,   -- 1674
      .assign "start" (.var "ls"),   -- 1675
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1676
      .jmp 1681,   -- 1677
      .choose "start" (.lit 3),   -- 1678
      .assign "start" (.add (.var "start") (.lit 1)),   -- 1679
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1680
      .jmp 1682,   -- 1681
      .jmp 1693,   -- 1682
      .choose "m" (.lit 3),   -- 1683
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1684
      .br (.ne (.var "x") (.sym "NULL" 0)) 1688,   -- 1685
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1686
      .jmp 1688,   -- 1687
      .assign "root" (.var "x"),   -- 1688
      .br (.ne (.var "root") (.sym "NULL" 0)) 1693,   -- 1689
      .assign "start" (.var "root"),   -- 1690
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1691
      .jmp 1693,   -- 1692
      .br (.ne (.var "root") (.sym "NULL" 0)) 1956,   -- 1693
      .assign "stk" (.lit 0),   -- 1694
      .assign "cur" (.var "start"),   -- 1695
      .assign "nl" (.lit 0),   -- 1696
      .choose "wk" (.lit 2),   -- 1697
      .br (.ne (.var "wk") (.lit 0)) 1711,   -- 1698
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1699
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1700
      .br (.ne (.var "sn") (.var "ov")) 1705,   -- 1701
      .assign "ov" (.var "sn"),   -- 1702
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1703
      .jmp 1701,   -- 1704
      .br (.eq (.var "ov") (.lit 1)) 1708,   -- 1705
      .prim "vnode_release(cur)",   -- 1706
      .jmp 1708,   -- 1707
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1708
      .assign "cur" (.var "root"),   -- 1709
      .jmp 1711,   -- 1710
      .br .tt 1925,   -- 1711
      .choose "wk" (.lit 5),   -- 1712
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 1750,   -- 1713
      .choose "lnk" (.lit 4),   -- 1714
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1715
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 1720,   -- 1716
      .choose "lnk" (.lit 4),   -- 1717
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1718
      .jmp 1716,   -- 1719
      .assign "stk" (.var "sq"),   -- 1720
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 1740,   -- 1721
      .choose "nd" (.lit 2),   -- 1722
      .br (.ne (.var "nd") (.lit 0)) 1736,   -- 1723
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1724
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1725
      .br (.ne (.var "sn") (.var "ov")) 1730,   -- 1726
      .assign "ov" (.var "sn"),   -- 1727
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1728
      .jmp 1726,   -- 1729
      .br (.eq (.var "ov") (.lit 1)) 1733,   -- 1730
      .prim "vnode_release(cur)",   -- 1731
      .jmp 1733,   -- 1732
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1733
      .jmp 1925,   -- 1734
      .jmp 1739,   -- 1735
      .assign "w" (.var "cur"),   -- 1736
      .assign "r" (.lit 0),   -- 1737
      .jmp 1925,   -- 1738
      .jmp 1749,   -- 1739
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 1740
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1741
      .br (.ne (.var "sn") (.var "ov")) 1746,   -- 1742
      .assign "ov" (.var "sn"),   -- 1743
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1744
      .jmp 1742,   -- 1745
      .br (.eq (.var "ov") (.lit 1)) 1749,   -- 1746
      .prim "vnode_release(lnk)",   -- 1747
      .jmp 1749,   -- 1748
      .jmp 1924,   -- 1749
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 1763,   -- 1750
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1751
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1752
      .br (.ne (.var "sn") (.var "ov")) 1757,   -- 1753
      .assign "ov" (.var "sn"),   -- 1754
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1755
      .jmp 1753,   -- 1756
      .br (.eq (.var "ov") (.lit 1)) 1760,   -- 1757
      .prim "vnode_release(cur)",   -- 1758
      .jmp 1760,   -- 1759
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 1760
      .jmp 1925,   -- 1761
      .jmp 1763,   -- 1762
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 1776,   -- 1763
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1764
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1765
      .br (.ne (.var "sn") (.var "ov")) 1770,   -- 1766
      .assign "ov" (.var "sn"),   -- 1767
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1768
      .jmp 1766,   -- 1769
      .br (.eq (.var "ov") (.lit 1)) 1773,   -- 1770
      .prim "vnode_release(cur)",   -- 1771
      .jmp 1773,   -- 1772
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1773
      .jmp 1925,   -- 1774
      .jmp 1776,   -- 1775
      .assign "dir" (.var "cur"),   -- 1776
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 1777
      .choose "sk" (.lit 4),   -- 1778
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 1792,   -- 1779
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1780
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1781
      .br (.ne (.var "sn") (.var "ov")) 1786,   -- 1782
      .assign "ov" (.var "sn"),   -- 1783
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1784
      .jmp 1782,   -- 1785
      .br (.eq (.var "ov") (.lit 1)) 1789,   -- 1786
      .prim "vnode_release(dir)",   -- 1787
      .jmp 1789,   -- 1788
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1789
      .jmp 1859,   -- 1790
      .jmp 1792,   -- 1791
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 1797,   -- 1792
      .assign "w" (.var "dir"),   -- 1793
      .assign "r" (.lit 0),   -- 1794
      .jmp 1859,   -- 1795
      .jmp 1797,   -- 1796
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 1821,   -- 1797
      .choose "m" (.lit 3),   -- 1798
      .br (.ne (.var "m") (.sym "NULL" 0)) 1820,   -- 1799
      .choose "x" (.lit 4),   -- 1800
      .br (.ne (.var "x") (.sym "NULL" 0)) 1804,   -- 1801
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1802
      .jmp 1804,   -- 1803
      .assign "c" (.var "x"),   -- 1804
      .br (.ne (.var "c") (.sym "NULL" 0)) 1818,   -- 1805
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1806
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1807
      .br (.ne (.var "sn") (.var "ov")) 1812,   -- 1808
      .assign "ov" (.var "sn"),   -- 1809
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1810
      .jmp 1808,   -- 1811
      .br (.eq (.var "ov") (.lit 1)) 1815,   -- 1812
      .prim "vnode_release(dir)",   -- 1813
      .jmp 1815,   -- 1814
      .assign "dir" (.var "c"),   -- 1815
      .choose "m" (.lit 3),   -- 1816
      .jmp 1819,   -- 1817
      .assign "m" (.sym "NULL" 0),   -- 1818
      .jmp 1799,   -- 1819
      .jmp 1821,   -- 1820
      .choose "w" (.lit 4),   -- 1821
      .br (.ne (.var "w") (.lit 0)) 1826,   -- 1822
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 1823
      .assign "r" (.lit 0),   -- 1824
      .jmp 1827,   -- 1825
      .assign "r" (.lit 1),   -- 1826
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1827
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1828
      .br (.ne (.var "sn") (.var "ov")) 1833,   -- 1829
      .assign "ov" (.var "sn"),   -- 1830
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1831
      .jmp 1829,   -- 1832
      .br (.eq (.var "ov") (.lit 1)) 1836,   -- 1833
      .prim "vnode_release(dir)",   -- 1834
      .jmp 1836,   -- 1835
      .br (.ne (.var "r") (.lit 0)) 1839,   -- 1836
      .jmp 1859,   -- 1837
      .jmp 1839,   -- 1838
      .choose "m" (.lit 3),   -- 1839
      .br (.ne (.var "m") (.sym "NULL" 0)) 1859,   -- 1840
      .choose "x" (.lit 4),   -- 1841
      .br (.ne (.var "x") (.sym "NULL" 0)) 1845,   -- 1842
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1843
      .jmp 1845,   -- 1844
      .assign "c" (.var "x"),   -- 1845
      .br (.ne (.var "c") (.sym "NULL" 0)) 1858,   -- 1846
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1847
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1848
      .br (.ne (.var "sn") (.var "ov")) 1853,   -- 1849
      .assign "ov" (.var "sn"),   -- 1850
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1851
      .jmp 1849,   -- 1852
      .br (.eq (.var "ov") (.lit 1)) 1856,   -- 1853
      .prim "vnode_release(w)",   -- 1854
      .jmp 1856,   -- 1855
      .assign "w" (.var "c"),   -- 1856
      .jmp 1858,   -- 1857
      .jmp 1859,   -- 1858
      .br (.ne (.var "r") (.lit 0)) 1871,   -- 1859
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1860
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1861
      .br (.ne (.var "sn") (.var "ov")) 1866,   -- 1862
      .assign "ov" (.var "sn"),   -- 1863
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1864
      .jmp 1862,   -- 1865
      .br (.eq (.var "ov") (.lit 1)) 1869,   -- 1866
      .prim "vnode_release(cur)",   -- 1867
      .jmp 1869,   -- 1868
      .jmp 1925,   -- 1869
      .jmp 1871,   -- 1870
      .choose "fol" (.lit 2),   -- 1871
      .br (.ne (.var "fol") (.lit 0)) 1914,   -- 1872
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 1873
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 1896,   -- 1874
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1875
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1876
      .br (.ne (.var "sn") (.var "ov")) 1881,   -- 1877
      .assign "ov" (.var "sn"),   -- 1878
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1879
      .jmp 1877,   -- 1880
      .br (.eq (.var "ov") (.lit 1)) 1884,   -- 1881
      .prim "vnode_release(w)",   -- 1882
      .jmp 1884,   -- 1883
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1884
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1885
      .br (.ne (.var "sn") (.var "ov")) 1890,   -- 1886
      .assign "ov" (.var "sn"),   -- 1887
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1888
      .jmp 1886,   -- 1889
      .br (.eq (.var "ov") (.lit 1)) 1893,   -- 1890
      .prim "vnode_release(cur)",   -- 1891
      .jmp 1893,   -- 1892
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 1893
      .jmp 1925,   -- 1894
      .jmp 1896,   -- 1895
      .br (.lt (.lit 3) (.var "w")) 1898,   -- 1896
      .jmp 1896,   -- 1897
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 1898
      .choose "wk" (.lit 2),   -- 1899
      .br (.ne (.var "wk") (.lit 0)) 1913,   -- 1900
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1901
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1902
      .br (.ne (.var "sn") (.var "ov")) 1907,   -- 1903
      .assign "ov" (.var "sn"),   -- 1904
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1905
      .jmp 1903,   -- 1906
      .br (.eq (.var "ov") (.lit 1)) 1910,   -- 1907
      .prim "vnode_release(cur)",   -- 1908
      .jmp 1910,   -- 1909
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1910
      .assign "cur" (.var "root"),   -- 1911
      .jmp 1913,   -- 1912
      .jmp 1924,   -- 1913
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1914
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1915
      .br (.ne (.var "sn") (.var "ov")) 1920,   -- 1916
      .assign "ov" (.var "sn"),   -- 1917
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1918
      .jmp 1916,   -- 1919
      .br (.eq (.var "ov") (.lit 1)) 1923,   -- 1920
      .prim "vnode_release(cur)",   -- 1921
      .jmp 1923,   -- 1922
      .assign "cur" (.var "w"),   -- 1923
      .jmp 1711,   -- 1924
      .br .tt 1946,   -- 1925
      .choose "lnk" (.lit 4),   -- 1926
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1927
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 1932,   -- 1928
      .choose "lnk" (.lit 4),   -- 1929
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1930
      .jmp 1928,   -- 1931
      .assign "stk" (.var "sq"),   -- 1932
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 1936,   -- 1933
      .jmp 1946,   -- 1934
      .jmp 1936,   -- 1935
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 1936
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1937
      .br (.ne (.var "sn") (.var "ov")) 1942,   -- 1938
      .assign "ov" (.var "sn"),   -- 1939
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1940
      .jmp 1938,   -- 1941
      .br (.eq (.var "ov") (.lit 1)) 1945,   -- 1942
      .prim "vnode_release(lnk)",   -- 1943
      .jmp 1945,   -- 1944
      .jmp 1925,   -- 1945
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1946
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1947
      .br (.ne (.var "sn") (.var "ov")) 1952,   -- 1948
      .assign "ov" (.var "sn"),   -- 1949
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1950
      .jmp 1948,   -- 1951
      .br (.eq (.var "ov") (.lit 1)) 1955,   -- 1952
      .prim "vnode_release(root)",   -- 1953
      .jmp 1955,   -- 1954
      .jmp 1957,   -- 1955
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1956
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1957
      .assign "t_" (.lit 0),   -- 1958
      .br (.eq (.var "r") (.lit 0)) 1962,   -- 1959
      .assign "hv" (.var "w"),   -- 1960
      .jmp 1962,   -- 1961
      .assign "h_" (.lit 0),   -- 1962
      .assign "h_" (.lit 0),   -- 1963
      .assign "h_" (.lit 0),   -- 1964
      .jmp 2382,   -- 1965
      .assign "g_" (.lit 0),   -- 1966
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1970,   -- 1967
      .assign "cr" (.lit 0),   -- 1968
      .jmp 2068,   -- 1969
      .assign "op" (.lit 7),   -- 1970
      .br (.eq (.var "hf") (.lit 0)) 1982,   -- 1971
      .choose "mf" (.lit 3),   -- 1972
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1973
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1974
      .br (.ne (.var "e") (.lit 0)) 1981,   -- 1975
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1976
      .br (.eq (.var "ok") (.var "e")) 1980,   -- 1977
      .assign "hf" (.var "mf"),   -- 1978
      .jmp 1980,   -- 1979
      .jmp 1981,   -- 1980
      .jmp 1982,   -- 1981
      .assign "h_" (.lit 0),   -- 1982
      .assign "h_" (.lit 0),   -- 1983
      .assign "h_" (.lit 0),   -- 1984
      .assign "op" (.lit 6),   -- 1985
      .br (.ne (.var "hf") (.lit 0)) 1991,   -- 1986
      .assign "f" (.var "hf"),   -- 1987
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1988
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1989
      .jmp 1991,   -- 1990
      .assign "h_" (.lit 0),   -- 1991
      .assign "h_" (.lit 0),   -- 1992
      .assign "h_" (.lit 0),   -- 1993
      .assign "cf" (.var "hf"),   -- 1994
      .br (.eq (.var "cf") (.sym "NULL" 0)) 1998,   -- 1995
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1996
      .jmp 2068,   -- 1997
      .assign "cr" (.lit 0),   -- 1998
      .assign "op" (.lit 9),   -- 1999
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 2008,   -- 2000
      .assign "f" (.var "hf"),   -- 2001
      .load "x" (Ref.at "fv" (.var "f")),   -- 2002
      .br (.ne (.var "x") (.sym "NULL" 0)) 2006,   -- 2003
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2004
      .jmp 2006,   -- 2005
      .assign "hv" (.var "x"),   -- 2006
      .jmp 2008,   -- 2007
      .assign "h_" (.lit 0),   -- 2008
      .assign "h_" (.lit 0),   -- 2009
      .assign "h_" (.lit 0),   -- 2010
      .assign "cv" (.var "hv"),   -- 2011
      .br (.eq (.var "cv") (.sym "NULL" 0)) 2015,   -- 2012
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2013
      .jmp 2037,   -- 2014
      .choose "d" (.lit 2),   -- 2015
      .br (.eq (.var "d") (.lit 0)) 2036,   -- 2016
      .assign "op" (.lit 3),   -- 2017
      .br (.ne (.var "hv") (.lit 0)) 2031,   -- 2018
      .assign "v" (.var "hv"),   -- 2019
      .assign "hv" (.lit 0),   -- 2020
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2021
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2022
      .br (.ne (.var "sn") (.var "ov")) 2027,   -- 2023
      .assign "ov" (.var "sn"),   -- 2024
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2025
      .jmp 2023,   -- 2026
      .br (.eq (.var "ov") (.lit 1)) 2030,   -- 2027
      .prim "vnode_release(v)",   -- 2028
      .jmp 2030,   -- 2029
      .jmp 2031,   -- 2030
      .assign "h_" (.lit 0),   -- 2031
      .assign "h_" (.lit 0),   -- 2032
      .assign "h_" (.lit 0),   -- 2033
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2034
      .jmp 2037,   -- 2035
      .assign "g_" (.lit 0),   -- 2036
      .assign "op" (.lit 8),   -- 2037
      .br (.ne (.var "hf") (.lit 0)) 2065,   -- 2038
      .assign "f" (.var "hf"),   -- 2039
      .assign "hf" (.lit 0),   -- 2040
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 2041
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2042
      .br (.ne (.var "sn") (.var "ov")) 2047,   -- 2043
      .assign "ov" (.var "sn"),   -- 2044
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2045
      .jmp 2043,   -- 2046
      .br (.ne (.var "ov") (.lit 1)) 2050,   -- 2047
      .jmp 2064,   -- 2048
      .jmp 2050,   -- 2049
      .prim "file_release(f)",   -- 2050
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 2051
      .br (.ne (.var "x") (.sym "NULL" 0)) 2063,   -- 2052
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2053
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2054
      .br (.ne (.var "sn") (.var "ov")) 2059,   -- 2055
      .assign "ov" (.var "sn"),   -- 2056
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2057
      .jmp 2055,   -- 2058
      .br (.eq (.var "ov") (.lit 1)) 2062,   -- 2059
      .prim "vnode_release(x)",   -- 2060
      .jmp 2062,   -- 2061
      .jmp 2063,   -- 2062
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 2063
      .jmp 2065,   -- 2064
      .assign "h_" (.lit 0),   -- 2065
      .assign "h_" (.lit 0),   -- 2066
      .assign "h_" (.lit 0),   -- 2067
      .br (.eq (.var "cr") (.lit 0)) 2382,   -- 2068
      .assign "op" (.lit 13),   -- 2069
      .assign "ls" (.var "hv"),   -- 2070
      .assign "lk" (.lit 0),   -- 2071
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2087,   -- 2072
      .choose "root" (.lit 4),   -- 2073
      .br (.ne (.var "root") (.lit 0)) 2077,   -- 2074
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2075
      .jmp 2077,   -- 2076
      .br (.ne (.var "root") (.sym "NULL" 0)) 2086,   -- 2077
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2082,   -- 2078
      .assign "start" (.var "ls"),   -- 2079
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2080
      .jmp 2085,   -- 2081
      .choose "start" (.lit 3),   -- 2082
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2083
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2084
      .jmp 2086,   -- 2085
      .jmp 2097,   -- 2086
      .choose "m" (.lit 3),   -- 2087
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2088
      .br (.ne (.var "x") (.sym "NULL" 0)) 2092,   -- 2089
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2090
      .jmp 2092,   -- 2091
      .assign "root" (.var "x"),   -- 2092
      .br (.ne (.var "root") (.sym "NULL" 0)) 2097,   -- 2093
      .assign "start" (.var "root"),   -- 2094
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2095
      .jmp 2097,   -- 2096
      .br (.ne (.var "root") (.sym "NULL" 0)) 2360,   -- 2097
      .assign "stk" (.lit 0),   -- 2098
      .assign "cur" (.var "start"),   -- 2099
      .assign "nl" (.lit 0),   -- 2100
      .choose "wk" (.lit 2),   -- 2101
      .br (.ne (.var "wk") (.lit 0)) 2115,   -- 2102
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2103
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2104
      .br (.ne (.var "sn") (.var "ov")) 2109,   -- 2105
      .assign "ov" (.var "sn"),   -- 2106
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2107
      .jmp 2105,   -- 2108
      .br (.eq (.var "ov") (.lit 1)) 2112,   -- 2109
      .prim "vnode_release(cur)",   -- 2110
      .jmp 2112,   -- 2111
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2112
      .assign "cur" (.var "root"),   -- 2113
      .jmp 2115,   -- 2114
      .br .tt 2329,   -- 2115
      .choose "wk" (.lit 5),   -- 2116
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2154,   -- 2117
      .choose "lnk" (.lit 4),   -- 2118
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2119
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 2124,   -- 2120
      .choose "lnk" (.lit 4),   -- 2121
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2122
      .jmp 2120,   -- 2123
      .assign "stk" (.var "sq"),   -- 2124
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 2144,   -- 2125
      .choose "nd" (.lit 2),   -- 2126
      .br (.ne (.var "nd") (.lit 0)) 2140,   -- 2127
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2128
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2129
      .br (.ne (.var "sn") (.var "ov")) 2134,   -- 2130
      .assign "ov" (.var "sn"),   -- 2131
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2132
      .jmp 2130,   -- 2133
      .br (.eq (.var "ov") (.lit 1)) 2137,   -- 2134
      .prim "vnode_release(cur)",   -- 2135
      .jmp 2137,   -- 2136
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2137
      .jmp 2329,   -- 2138
      .jmp 2143,   -- 2139
      .assign "w" (.var "cur"),   -- 2140
      .assign "r" (.lit 0),   -- 2141
      .jmp 2329,   -- 2142
      .jmp 2153,   -- 2143
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 2144
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2145
      .br (.ne (.var "sn") (.var "ov")) 2150,   -- 2146
      .assign "ov" (.var "sn"),   -- 2147
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2148
      .jmp 2146,   -- 2149
      .br (.eq (.var "ov") (.lit 1)) 2153,   -- 2150
      .prim "vnode_release(lnk)",   -- 2151
      .jmp 2153,   -- 2152
      .jmp 2328,   -- 2153
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2167,   -- 2154
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2155
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2156
      .br (.ne (.var "sn") (.var "ov")) 2161,   -- 2157
      .assign "ov" (.var "sn"),   -- 2158
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2159
      .jmp 2157,   -- 2160
      .br (.eq (.var "ov") (.lit 1)) 2164,   -- 2161
      .prim "vnode_release(cur)",   -- 2162
      .jmp 2164,   -- 2163
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2164
      .jmp 2329,   -- 2165
      .jmp 2167,   -- 2166
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2180,   -- 2167
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2168
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2169
      .br (.ne (.var "sn") (.var "ov")) 2174,   -- 2170
      .assign "ov" (.var "sn"),   -- 2171
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2172
      .jmp 2170,   -- 2173
      .br (.eq (.var "ov") (.lit 1)) 2177,   -- 2174
      .prim "vnode_release(cur)",   -- 2175
      .jmp 2177,   -- 2176
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2177
      .jmp 2329,   -- 2178
      .jmp 2180,   -- 2179
      .assign "dir" (.var "cur"),   -- 2180
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 2181
      .choose "sk" (.lit 4),   -- 2182
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2196,   -- 2183
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2184
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2185
      .br (.ne (.var "sn") (.var "ov")) 2190,   -- 2186
      .assign "ov" (.var "sn"),   -- 2187
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2188
      .jmp 2186,   -- 2189
      .br (.eq (.var "ov") (.lit 1)) 2193,   -- 2190
      .prim "vnode_release(dir)",   -- 2191
      .jmp 2193,   -- 2192
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2193
      .jmp 2263,   -- 2194
      .jmp 2196,   -- 2195
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2201,   -- 2196
      .assign "w" (.var "dir"),   -- 2197
      .assign "r" (.lit 0),   -- 2198
      .jmp 2263,   -- 2199
      .jmp 2201,   -- 2200
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2225,   -- 2201
      .choose "m" (.lit 3),   -- 2202
      .br (.ne (.var "m") (.sym "NULL" 0)) 2224,   -- 2203
      .choose "x" (.lit 4),   -- 2204
      .br (.ne (.var "x") (.sym "NULL" 0)) 2208,   -- 2205
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2206
      .jmp 2208,   -- 2207
      .assign "c" (.var "x"),   -- 2208
      .br (.ne (.var "c") (.sym "NULL" 0)) 2222,   -- 2209
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2210
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2211
      .br (.ne (.var "sn") (.var "ov")) 2216,   -- 2212
      .assign "ov" (.var "sn"),   -- 2213
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2214
      .jmp 2212,   -- 2215
      .br (.eq (.var "ov") (.lit 1)) 2219,   -- 2216
      .prim "vnode_release(dir)",   -- 2217
      .jmp 2219,   -- 2218
      .assign "dir" (.var "c"),   -- 2219
      .choose "m" (.lit 3),   -- 2220
      .jmp 2223,   -- 2221
      .assign "m" (.sym "NULL" 0),   -- 2222
      .jmp 2203,   -- 2223
      .jmp 2225,   -- 2224
      .choose "w" (.lit 4),   -- 2225
      .br (.ne (.var "w") (.lit 0)) 2230,   -- 2226
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2227
      .assign "r" (.lit 0),   -- 2228
      .jmp 2231,   -- 2229
      .assign "r" (.lit 1),   -- 2230
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2231
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2232
      .br (.ne (.var "sn") (.var "ov")) 2237,   -- 2233
      .assign "ov" (.var "sn"),   -- 2234
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2235
      .jmp 2233,   -- 2236
      .br (.eq (.var "ov") (.lit 1)) 2240,   -- 2237
      .prim "vnode_release(dir)",   -- 2238
      .jmp 2240,   -- 2239
      .br (.ne (.var "r") (.lit 0)) 2243,   -- 2240
      .jmp 2263,   -- 2241
      .jmp 2243,   -- 2242
      .choose "m" (.lit 3),   -- 2243
      .br (.ne (.var "m") (.sym "NULL" 0)) 2263,   -- 2244
      .choose "x" (.lit 4),   -- 2245
      .br (.ne (.var "x") (.sym "NULL" 0)) 2249,   -- 2246
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2247
      .jmp 2249,   -- 2248
      .assign "c" (.var "x"),   -- 2249
      .br (.ne (.var "c") (.sym "NULL" 0)) 2262,   -- 2250
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2251
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2252
      .br (.ne (.var "sn") (.var "ov")) 2257,   -- 2253
      .assign "ov" (.var "sn"),   -- 2254
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2255
      .jmp 2253,   -- 2256
      .br (.eq (.var "ov") (.lit 1)) 2260,   -- 2257
      .prim "vnode_release(w)",   -- 2258
      .jmp 2260,   -- 2259
      .assign "w" (.var "c"),   -- 2260
      .jmp 2262,   -- 2261
      .jmp 2263,   -- 2262
      .br (.ne (.var "r") (.lit 0)) 2275,   -- 2263
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2264
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2265
      .br (.ne (.var "sn") (.var "ov")) 2270,   -- 2266
      .assign "ov" (.var "sn"),   -- 2267
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2268
      .jmp 2266,   -- 2269
      .br (.eq (.var "ov") (.lit 1)) 2273,   -- 2270
      .prim "vnode_release(cur)",   -- 2271
      .jmp 2273,   -- 2272
      .jmp 2329,   -- 2273
      .jmp 2275,   -- 2274
      .choose "fol" (.lit 2),   -- 2275
      .br (.ne (.var "fol") (.lit 0)) 2318,   -- 2276
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 2277
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 2300,   -- 2278
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2279
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2280
      .br (.ne (.var "sn") (.var "ov")) 2285,   -- 2281
      .assign "ov" (.var "sn"),   -- 2282
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2283
      .jmp 2281,   -- 2284
      .br (.eq (.var "ov") (.lit 1)) 2288,   -- 2285
      .prim "vnode_release(w)",   -- 2286
      .jmp 2288,   -- 2287
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2288
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2289
      .br (.ne (.var "sn") (.var "ov")) 2294,   -- 2290
      .assign "ov" (.var "sn"),   -- 2291
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2292
      .jmp 2290,   -- 2293
      .br (.eq (.var "ov") (.lit 1)) 2297,   -- 2294
      .prim "vnode_release(cur)",   -- 2295
      .jmp 2297,   -- 2296
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 2297
      .jmp 2329,   -- 2298
      .jmp 2300,   -- 2299
      .br (.lt (.lit 3) (.var "w")) 2302,   -- 2300
      .jmp 2300,   -- 2301
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 2302
      .choose "wk" (.lit 2),   -- 2303
      .br (.ne (.var "wk") (.lit 0)) 2317,   -- 2304
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2305
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2306
      .br (.ne (.var "sn") (.var "ov")) 2311,   -- 2307
      .assign "ov" (.var "sn"),   -- 2308
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2309
      .jmp 2307,   -- 2310
      .br (.eq (.var "ov") (.lit 1)) 2314,   -- 2311
      .prim "vnode_release(cur)",   -- 2312
      .jmp 2314,   -- 2313
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2314
      .assign "cur" (.var "root"),   -- 2315
      .jmp 2317,   -- 2316
      .jmp 2328,   -- 2317
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2318
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2319
      .br (.ne (.var "sn") (.var "ov")) 2324,   -- 2320
      .assign "ov" (.var "sn"),   -- 2321
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2322
      .jmp 2320,   -- 2323
      .br (.eq (.var "ov") (.lit 1)) 2327,   -- 2324
      .prim "vnode_release(cur)",   -- 2325
      .jmp 2327,   -- 2326
      .assign "cur" (.var "w"),   -- 2327
      .jmp 2115,   -- 2328
      .br .tt 2350,   -- 2329
      .choose "lnk" (.lit 4),   -- 2330
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2331
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 2336,   -- 2332
      .choose "lnk" (.lit 4),   -- 2333
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2334
      .jmp 2332,   -- 2335
      .assign "stk" (.var "sq"),   -- 2336
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 2340,   -- 2337
      .jmp 2350,   -- 2338
      .jmp 2340,   -- 2339
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 2340
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2341
      .br (.ne (.var "sn") (.var "ov")) 2346,   -- 2342
      .assign "ov" (.var "sn"),   -- 2343
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2344
      .jmp 2342,   -- 2345
      .br (.eq (.var "ov") (.lit 1)) 2349,   -- 2346
      .prim "vnode_release(lnk)",   -- 2347
      .jmp 2349,   -- 2348
      .jmp 2329,   -- 2349
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 2350
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2351
      .br (.ne (.var "sn") (.var "ov")) 2356,   -- 2352
      .assign "ov" (.var "sn"),   -- 2353
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2354
      .jmp 2352,   -- 2355
      .br (.eq (.var "ov") (.lit 1)) 2359,   -- 2356
      .prim "vnode_release(root)",   -- 2357
      .jmp 2359,   -- 2358
      .jmp 2361,   -- 2359
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 2360
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 2361
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2375,   -- 2362
      .assign "v" (.var "hv"),   -- 2363
      .assign "hv" (.lit 0),   -- 2364
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2365
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2366
      .br (.ne (.var "sn") (.var "ov")) 2371,   -- 2367
      .assign "ov" (.var "sn"),   -- 2368
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2369
      .jmp 2367,   -- 2370
      .br (.eq (.var "ov") (.lit 1)) 2374,   -- 2371
      .prim "vnode_release(v)",   -- 2372
      .jmp 2374,   -- 2373
      .jmp 2375,   -- 2374
      .br (.eq (.var "r") (.lit 0)) 2378,   -- 2375
      .assign "hv" (.var "w"),   -- 2376
      .jmp 2378,   -- 2377
      .assign "h_" (.lit 0),   -- 2378
      .assign "h_" (.lit 0),   -- 2379
      .assign "h_" (.lit 0),   -- 2380
      .jmp 2382,   -- 2381
      .assign "cv" (.var "hv"),   -- 2382
      .br (.ne (.var "cv") (.sym "NULL" 0)) 2403,   -- 2383
      .choose "cr" (.lit 18446744073709551616),   -- 2384
      .assign "op" (.lit 3),   -- 2385
      .br (.ne (.var "hv") (.lit 0)) 2399,   -- 2386
      .assign "v" (.var "hv"),   -- 2387
      .assign "hv" (.lit 0),   -- 2388
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2389
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2390
      .br (.ne (.var "sn") (.var "ov")) 2395,   -- 2391
      .assign "ov" (.var "sn"),   -- 2392
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2393
      .jmp 2391,   -- 2394
      .br (.eq (.var "ov") (.lit 1)) 2398,   -- 2395
      .prim "vnode_release(v)",   -- 2396
      .jmp 2398,   -- 2397
      .jmp 2399,   -- 2398
      .assign "h_" (.lit 0),   -- 2399
      .assign "h_" (.lit 0),   -- 2400
      .assign "h_" (.lit 0),   -- 2401
      .jmp 2403,   -- 2402
      .jmp 5595,   -- 2403
      .br (.eq (.var "kind") (.lit 2)) 3634,   -- 2404
      .choose "ce" (.lit 2),   -- 2405
      .br (.ne (.var "ce") (.lit 0)) 2507,   -- 2406
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 2410,   -- 2407
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 2408
      .jmp 2506,   -- 2409
      .assign "op" (.lit 7),   -- 2410
      .br (.eq (.var "hf") (.lit 0)) 2422,   -- 2411
      .choose "mf" (.lit 3),   -- 2412
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 2413
      .load "e" (Ref.at "fext" (.var "mf")),   -- 2414
      .br (.ne (.var "e") (.lit 0)) 2421,   -- 2415
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 2416
      .br (.eq (.var "ok") (.var "e")) 2420,   -- 2417
      .assign "hf" (.var "mf"),   -- 2418
      .jmp 2420,   -- 2419
      .jmp 2421,   -- 2420
      .jmp 2422,   -- 2421
      .assign "h_" (.lit 0),   -- 2422
      .assign "h_" (.lit 0),   -- 2423
      .assign "h_" (.lit 0),   -- 2424
      .assign "op" (.lit 6),   -- 2425
      .br (.ne (.var "hf") (.lit 0)) 2431,   -- 2426
      .assign "f" (.var "hf"),   -- 2427
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 2428
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 2429
      .jmp 2431,   -- 2430
      .assign "h_" (.lit 0),   -- 2431
      .assign "h_" (.lit 0),   -- 2432
      .assign "h_" (.lit 0),   -- 2433
      .assign "cf" (.var "hf"),   -- 2434
      .br (.eq (.var "cf") (.sym "NULL" 0)) 2438,   -- 2435
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2436
      .jmp 2506,   -- 2437
      .assign "op" (.lit 9),   -- 2438
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 2447,   -- 2439
      .assign "f" (.var "hf"),   -- 2440
      .load "x" (Ref.at "fv" (.var "f")),   -- 2441
      .br (.ne (.var "x") (.sym "NULL" 0)) 2445,   -- 2442
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2443
      .jmp 2445,   -- 2444
      .assign "hv" (.var "x"),   -- 2445
      .jmp 2447,   -- 2446
      .assign "h_" (.lit 0),   -- 2447
      .assign "h_" (.lit 0),   -- 2448
      .assign "h_" (.lit 0),   -- 2449
      .assign "cv" (.var "hv"),   -- 2450
      .br (.eq (.var "cv") (.sym "NULL" 0)) 2454,   -- 2451
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 2452
      .jmp 2475,   -- 2453
      .choose "cr" (.lit 18446744073709551616),   -- 2454
      .br (.eq (.var "cr") (.sym "ERR(EINVAL)" 18446744073709551594)) 2458,   -- 2455
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 2456
      .jmp 2458,   -- 2457
      .assign "op" (.lit 3),   -- 2458
      .br (.ne (.var "hv") (.lit 0)) 2472,   -- 2459
      .assign "v" (.var "hv"),   -- 2460
      .assign "hv" (.lit 0),   -- 2461
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2462
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2463
      .br (.ne (.var "sn") (.var "ov")) 2468,   -- 2464
      .assign "ov" (.var "sn"),   -- 2465
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2466
      .jmp 2464,   -- 2467
      .br (.eq (.var "ov") (.lit 1)) 2471,   -- 2468
      .prim "vnode_release(v)",   -- 2469
      .jmp 2471,   -- 2470
      .jmp 2472,   -- 2471
      .assign "h_" (.lit 0),   -- 2472
      .assign "h_" (.lit 0),   -- 2473
      .assign "h_" (.lit 0),   -- 2474
      .assign "op" (.lit 8),   -- 2475
      .br (.ne (.var "hf") (.lit 0)) 2503,   -- 2476
      .assign "f" (.var "hf"),   -- 2477
      .assign "hf" (.lit 0),   -- 2478
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 2479
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2480
      .br (.ne (.var "sn") (.var "ov")) 2485,   -- 2481
      .assign "ov" (.var "sn"),   -- 2482
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2483
      .jmp 2481,   -- 2484
      .br (.ne (.var "ov") (.lit 1)) 2488,   -- 2485
      .jmp 2502,   -- 2486
      .jmp 2488,   -- 2487
      .prim "file_release(f)",   -- 2488
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 2489
      .br (.ne (.var "x") (.sym "NULL" 0)) 2501,   -- 2490
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2491
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2492
      .br (.ne (.var "sn") (.var "ov")) 2497,   -- 2493
      .assign "ov" (.var "sn"),   -- 2494
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2495
      .jmp 2493,   -- 2496
      .br (.eq (.var "ov") (.lit 1)) 2500,   -- 2497
      .prim "vnode_release(x)",   -- 2498
      .jmp 2500,   -- 2499
      .jmp 2501,   -- 2500
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 2501
      .jmp 2503,   -- 2502
      .assign "h_" (.lit 0),   -- 2503
      .assign "h_" (.lit 0),   -- 2504
      .assign "h_" (.lit 0),   -- 2505
      .jmp 3633,   -- 2506
      .choose "ce" (.lit 2),   -- 2507
      .br (.ne (.var "ce") (.lit 0)) 2893,   -- 2508
      .choose "a" (.lit 2),   -- 2509
      .br (.eq (.var "a") (.lit 0)) 2513,   -- 2510
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 2511
      .jmp 2892,   -- 2512
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 2815,   -- 2513
      .assign "op" (.lit 13),   -- 2514
      .assign "ls" (.var "hv"),   -- 2515
      .assign "lk" (.lit 0),   -- 2516
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2532,   -- 2517
      .choose "root" (.lit 4),   -- 2518
      .br (.ne (.var "root") (.lit 0)) 2522,   -- 2519
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2520
      .jmp 2522,   -- 2521
      .br (.ne (.var "root") (.sym "NULL" 0)) 2531,   -- 2522
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2527,   -- 2523
      .assign "start" (.var "ls"),   -- 2524
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2525
      .jmp 2530,   -- 2526
      .choose "start" (.lit 3),   -- 2527
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2528
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2529
      .jmp 2531,   -- 2530
      .jmp 2542,   -- 2531
      .choose "m" (.lit 3),   -- 2532
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2533
      .br (.ne (.var "x") (.sym "NULL" 0)) 2537,   -- 2534
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2535
      .jmp 2537,   -- 2536
      .assign "root" (.var "x"),   -- 2537
      .br (.ne (.var "root") (.sym "NULL" 0)) 2542,   -- 2538
      .assign "start" (.var "root"),   -- 2539
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2540
      .jmp 2542,   -- 2541
      .br (.ne (.var "root") (.sym "NULL" 0)) 2805,   -- 2542
      .assign "stk" (.lit 0),   -- 2543
      .assign "cur" (.var "start"),   -- 2544
      .assign "nl" (.lit 0),   -- 2545
      .choose "wk" (.lit 2),   -- 2546
      .br (.ne (.var "wk") (.lit 0)) 2560,   -- 2547
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2548
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2549
      .br (.ne (.var "sn") (.var "ov")) 2554,   -- 2550
      .assign "ov" (.var "sn"),   -- 2551
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2552
      .jmp 2550,   -- 2553
      .br (.eq (.var "ov") (.lit 1)) 2557,   -- 2554
      .prim "vnode_release(cur)",   -- 2555
      .jmp 2557,   -- 2556
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2557
      .assign "cur" (.var "root"),   -- 2558
      .jmp 2560,   -- 2559
      .br .tt 2774,   -- 2560
      .choose "wk" (.lit 5),   -- 2561
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2599,   -- 2562
      .choose "lnk" (.lit 4),   -- 2563
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2564
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 2569,   -- 2565
      .choose "lnk" (.lit 4),   -- 2566
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2567
      .jmp 2565,   -- 2568
      .assign "stk" (.var "sq"),   -- 2569
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 2589,   -- 2570
      .choose "nd" (.lit 2),   -- 2571
      .br (.ne (.var "nd") (.lit 0)) 2585,   -- 2572
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2573
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2574
      .br (.ne (.var "sn") (.var "ov")) 2579,   -- 2575
      .assign "ov" (.var "sn"),   -- 2576
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2577
      .jmp 2575,   -- 2578
      .br (.eq (.var "ov") (.lit 1)) 2582,   -- 2579
      .prim "vnode_release(cur)",   -- 2580
      .jmp 2582,   -- 2581
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2582
      .jmp 2774,   -- 2583
      .jmp 2588,   -- 2584
      .assign "w" (.var "cur"),   -- 2585
      .assign "r" (.lit 0),   -- 2586
      .jmp 2774,   -- 2587
      .jmp 2598,   -- 2588
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 2589
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2590
      .br (.ne (.var "sn") (.var "ov")) 2595,   -- 2591
      .assign "ov" (.var "sn"),   -- 2592
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2593
      .jmp 2591,   -- 2594
      .br (.eq (.var "ov") (.lit 1)) 2598,   -- 2595
      .prim "vnode_release(lnk)",   -- 2596
      .jmp 2598,   -- 2597
      .jmp 2773,   -- 2598
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2612,   -- 2599
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2600
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2601
      .br (.ne (.var "sn") (.var "ov")) 2606,   -- 2602
      .assign "ov" (.var "sn"),   -- 2603
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2604
      .jmp 2602,   -- 2605
      .br (.eq (.var "ov") (.lit 1)) 2609,   -- 2606
      .prim "vnode_release(cur)",   -- 2607
      .jmp 2609,   -- 2608
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2609
      .jmp 2774,   -- 2610
      .jmp 2612,   -- 2611
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2625,   -- 2612
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2613
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2614
      .br (.ne (.var "sn") (.var "ov")) 2619,   -- 2615
      .assign "ov" (.var "sn"),   -- 2616
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2617
      .jmp 2615,   -- 2618
      .br (.eq (.var "ov") (.lit 1)) 2622,   -- 2619
      .prim "vnode_release(cur)",   -- 2620
      .jmp 2622,   -- 2621
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2622
      .jmp 2774,   -- 2623
      .jmp 2625,   -- 2624
      .assign "dir" (.var "cur"),   -- 2625
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 2626
      .choose "sk" (.lit 4),   -- 2627
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2641,   -- 2628
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2629
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2630
      .br (.ne (.var "sn") (.var "ov")) 2635,   -- 2631
      .assign "ov" (.var "sn"),   -- 2632
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2633
      .jmp 2631,   -- 2634
      .br (.eq (.var "ov") (.lit 1)) 2638,   -- 2635
      .prim "vnode_release(dir)",   -- 2636
      .jmp 2638,   -- 2637
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2638
      .jmp 2708,   -- 2639
      .jmp 2641,   -- 2640
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2646,   -- 2641
      .assign "w" (.var "dir"),   -- 2642
      .assign "r" (.lit 0),   -- 2643
      .jmp 2708,   -- 2644
      .jmp 2646,   -- 2645
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2670,   -- 2646
      .choose "m" (.lit 3),   -- 2647
      .br (.ne (.var "m") (.sym "NULL" 0)) 2669,   -- 2648
      .choose "x" (.lit 4),   -- 2649
      .br (.ne (.var "x") (.sym "NULL" 0)) 2653,   -- 2650
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2651
      .jmp 2653,   -- 2652
      .assign "c" (.var "x"),   -- 2653
      .br (.ne (.var "c") (.sym "NULL" 0)) 2667,   -- 2654
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2655
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2656
      .br (.ne (.var "sn") (.var "ov")) 2661,   -- 2657
      .assign "ov" (.var "sn"),   -- 2658
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2659
      .jmp 2657,   -- 2660
      .br (.eq (.var "ov") (.lit 1)) 2664,   -- 2661
      .prim "vnode_release(dir)",   -- 2662
      .jmp 2664,   -- 2663
      .assign "dir" (.var "c"),   -- 2664
      .choose "m" (.lit 3),   -- 2665
      .jmp 2668,   -- 2666
      .assign "m" (.sym "NULL" 0),   -- 2667
      .jmp 2648,   -- 2668
      .jmp 2670,   -- 2669
      .choose "w" (.lit 4),   -- 2670
      .br (.ne (.var "w") (.lit 0)) 2675,   -- 2671
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2672
      .assign "r" (.lit 0),   -- 2673
      .jmp 2676,   -- 2674
      .assign "r" (.lit 1),   -- 2675
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2676
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2677
      .br (.ne (.var "sn") (.var "ov")) 2682,   -- 2678
      .assign "ov" (.var "sn"),   -- 2679
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2680
      .jmp 2678,   -- 2681
      .br (.eq (.var "ov") (.lit 1)) 2685,   -- 2682
      .prim "vnode_release(dir)",   -- 2683
      .jmp 2685,   -- 2684
      .br (.ne (.var "r") (.lit 0)) 2688,   -- 2685
      .jmp 2708,   -- 2686
      .jmp 2688,   -- 2687
      .choose "m" (.lit 3),   -- 2688
      .br (.ne (.var "m") (.sym "NULL" 0)) 2708,   -- 2689
      .choose "x" (.lit 4),   -- 2690
      .br (.ne (.var "x") (.sym "NULL" 0)) 2694,   -- 2691
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2692
      .jmp 2694,   -- 2693
      .assign "c" (.var "x"),   -- 2694
      .br (.ne (.var "c") (.sym "NULL" 0)) 2707,   -- 2695
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2696
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2697
      .br (.ne (.var "sn") (.var "ov")) 2702,   -- 2698
      .assign "ov" (.var "sn"),   -- 2699
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2700
      .jmp 2698,   -- 2701
      .br (.eq (.var "ov") (.lit 1)) 2705,   -- 2702
      .prim "vnode_release(w)",   -- 2703
      .jmp 2705,   -- 2704
      .assign "w" (.var "c"),   -- 2705
      .jmp 2707,   -- 2706
      .jmp 2708,   -- 2707
      .br (.ne (.var "r") (.lit 0)) 2720,   -- 2708
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2709
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2710
      .br (.ne (.var "sn") (.var "ov")) 2715,   -- 2711
      .assign "ov" (.var "sn"),   -- 2712
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2713
      .jmp 2711,   -- 2714
      .br (.eq (.var "ov") (.lit 1)) 2718,   -- 2715
      .prim "vnode_release(cur)",   -- 2716
      .jmp 2718,   -- 2717
      .jmp 2774,   -- 2718
      .jmp 2720,   -- 2719
      .choose "fol" (.lit 2),   -- 2720
      .br (.ne (.var "fol") (.lit 0)) 2763,   -- 2721
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 2722
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 2745,   -- 2723
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2724
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2725
      .br (.ne (.var "sn") (.var "ov")) 2730,   -- 2726
      .assign "ov" (.var "sn"),   -- 2727
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2728
      .jmp 2726,   -- 2729
      .br (.eq (.var "ov") (.lit 1)) 2733,   -- 2730
      .prim "vnode_release(w)",   -- 2731
      .jmp 2733,   -- 2732
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2733
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2734
      .br (.ne (.var "sn") (.var "ov")) 2739,   -- 2735
      .assign "ov" (.var "sn"),   -- 2736
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2737
      .jmp 2735,   -- 2738
      .br (.eq (.var "ov") (.lit 1)) 2742,   -- 2739
      .prim "vnode_release(cur)",   -- 2740
      .jmp 2742,   -- 2741
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 2742
      .jmp 2774,   -- 2743
      .jmp 2745,   -- 2744
      .br (.lt (.lit 3) (.var "w")) 2747,   -- 2745
      .jmp 2745,   -- 2746
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 2747
      .choose "wk" (.lit 2),   -- 2748
      .br (.ne (.var "wk") (.lit 0)) 2762,   -- 2749
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2750
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2751
      .br (.ne (.var "sn") (.var "ov")) 2756,   -- 2752
      .assign "ov" (.var "sn"),   -- 2753
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2754
      .jmp 2752,   -- 2755
      .br (.eq (.var "ov") (.lit 1)) 2759,   -- 2756
      .prim "vnode_release(cur)",   -- 2757
      .jmp 2759,   -- 2758
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2759
      .assign "cur" (.var "root"),   -- 2760
      .jmp 2762,   -- 2761
      .jmp 2773,   -- 2762
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2763
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2764
      .br (.ne (.var "sn") (.var "ov")) 2769,   -- 2765
      .assign "ov" (.var "sn"),   -- 2766
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2767
      .jmp 2765,   -- 2768
      .br (.eq (.var "ov") (.lit 1)) 2772,   -- 2769
      .prim "vnode_release(cur)",   -- 2770
      .jmp 2772,   -- 2771
      .assign "cur" (.var "w"),   -- 2772
      .jmp 2560,   -- 2773
      .br .tt 2795,   -- 2774
      .choose "lnk" (.lit 4),   -- 2775
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2776
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 2781,   -- 2777
      .choose "lnk" (.lit 4),   -- 2778
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2779
      .jmp 2777,   -- 2780
      .assign "stk" (.var "sq"),   -- 2781
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 2785,   -- 2782
      .jmp 2795,   -- 2783
      .jmp 2785,   -- 2784
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 2785
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2786
      .br (.ne (.var "sn") (.var "ov")) 2791,   -- 2787
      .assign "ov" (.var "sn"),   -- 2788
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2789
      .jmp 2787,   -- 2790
      .br (.eq (.var "ov") (.lit 1)) 2794,   -- 2791
      .prim "vnode_release(lnk)",   -- 2792
      .jmp 2794,   -- 2793
      .jmp 2774,   -- 2794
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 2795
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2796
      .br (.ne (.var "sn") (.var "ov")) 2801,   -- 2797
      .assign "ov" (.var "sn"),   -- 2798
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2799
      .jmp 2797,   -- 2800
      .br (.eq (.var "ov") (.lit 1)) 2804,   -- 2801
      .prim "vnode_release(root)",   -- 2802
      .jmp 2804,   -- 2803
      .jmp 2806,   -- 2804
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 2805
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 2806
      .assign "t_" (.lit 0),   -- 2807
      .br (.eq (.var "r") (.lit 0)) 2811,   -- 2808
      .assign "hv" (.var "w"),   -- 2809
      .jmp 2811,   -- 2810
      .assign "h_" (.lit 0),   -- 2811
      .assign "h_" (.lit 0),   -- 2812
      .assign "h_" (.lit 0),   -- 2813
      .jmp 2892,   -- 2814
      .assign "op" (.lit 7),   -- 2815
      .br (.eq (.var "hf") (.lit 0)) 2827,   -- 2816
      .choose "mf" (.lit 3),   -- 2817
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 2818
      .load "e" (Ref.at "fext" (.var "mf")),   -- 2819
      .br (.ne (.var "e") (.lit 0)) 2826,   -- 2820
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 2821
      .br (.eq (.var "ok") (.var "e")) 2825,   -- 2822
      .assign "hf" (.var "mf"),   -- 2823
      .jmp 2825,   -- 2824
      .jmp 2826,   -- 2825
      .jmp 2827,   -- 2826
      .assign "h_" (.lit 0),   -- 2827
      .assign "h_" (.lit 0),   -- 2828
      .assign "h_" (.lit 0),   -- 2829
      .assign "op" (.lit 6),   -- 2830
      .br (.ne (.var "hf") (.lit 0)) 2836,   -- 2831
      .assign "f" (.var "hf"),   -- 2832
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 2833
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 2834
      .jmp 2836,   -- 2835
      .assign "h_" (.lit 0),   -- 2836
      .assign "h_" (.lit 0),   -- 2837
      .assign "h_" (.lit 0),   -- 2838
      .assign "cf" (.var "hf"),   -- 2839
      .br (.eq (.var "cf") (.sym "NULL" 0)) 2843,   -- 2840
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2841
      .jmp 2892,   -- 2842
      .assign "op" (.lit 9),   -- 2843
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 2852,   -- 2844
      .assign "f" (.var "hf"),   -- 2845
      .load "x" (Ref.at "fv" (.var "f")),   -- 2846
      .br (.ne (.var "x") (.sym "NULL" 0)) 2850,   -- 2847
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2848
      .jmp 2850,   -- 2849
      .assign "hv" (.var "x"),   -- 2850
      .jmp 2852,   -- 2851
      .assign "h_" (.lit 0),   -- 2852
      .assign "h_" (.lit 0),   -- 2853
      .assign "h_" (.lit 0),   -- 2854
      .assign "cv" (.var "hv"),   -- 2855
      .br (.eq (.var "cv") (.sym "NULL" 0)) 2859,   -- 2856
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2857
      .jmp 2861,   -- 2858
      .assign "cr" (.lit 0),   -- 2859
      .assign "g_" (.lit 0),   -- 2860
      .assign "op" (.lit 8),   -- 2861
      .br (.ne (.var "hf") (.lit 0)) 2889,   -- 2862
      .assign "f" (.var "hf"),   -- 2863
      .assign "hf" (.lit 0),   -- 2864
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 2865
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2866
      .br (.ne (.var "sn") (.var "ov")) 2871,   -- 2867
      .assign "ov" (.var "sn"),   -- 2868
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2869
      .jmp 2867,   -- 2870
      .br (.ne (.var "ov") (.lit 1)) 2874,   -- 2871
      .jmp 2888,   -- 2872
      .jmp 2874,   -- 2873
      .prim "file_release(f)",   -- 2874
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 2875
      .br (.ne (.var "x") (.sym "NULL" 0)) 2887,   -- 2876
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2877
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2878
      .br (.ne (.var "sn") (.var "ov")) 2883,   -- 2879
      .assign "ov" (.var "sn"),   -- 2880
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2881
      .jmp 2879,   -- 2882
      .br (.eq (.var "ov") (.lit 1)) 2886,   -- 2883
      .prim "vnode_release(x)",   -- 2884
      .jmp 2886,   -- 2885
      .jmp 2887,   -- 2886
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 2887
      .jmp 2889,   -- 2888
      .assign "h_" (.lit 0),   -- 2889
      .assign "h_" (.lit 0),   -- 2890
      .assign "h_" (.lit 0),   -- 2891
      .jmp 3612,   -- 2892
      .choose "b" (.lit 2),   -- 2893
      .br (.ne (.var "b") (.lit 0)) 3196,   -- 2894
      .assign "op" (.lit 13),   -- 2895
      .assign "ls" (.var "hv"),   -- 2896
      .assign "lk" (.lit 0),   -- 2897
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2913,   -- 2898
      .choose "root" (.lit 4),   -- 2899
      .br (.ne (.var "root") (.lit 0)) 2903,   -- 2900
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2901
      .jmp 2903,   -- 2902
      .br (.ne (.var "root") (.sym "NULL" 0)) 2912,   -- 2903
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2908,   -- 2904
      .assign "start" (.var "ls"),   -- 2905
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2906
      .jmp 2911,   -- 2907
      .choose "start" (.lit 3),   -- 2908
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2909
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2910
      .jmp 2912,   -- 2911
      .jmp 2923,   -- 2912
      .choose "m" (.lit 3),   -- 2913
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2914
      .br (.ne (.var "x") (.sym "NULL" 0)) 2918,   -- 2915
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2916
      .jmp 2918,   -- 2917
      .assign "root" (.var "x"),   -- 2918
      .br (.ne (.var "root") (.sym "NULL" 0)) 2923,   -- 2919
      .assign "start" (.var "root"),   -- 2920
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2921
      .jmp 2923,   -- 2922
      .br (.ne (.var "root") (.sym "NULL" 0)) 3186,   -- 2923
      .assign "stk" (.lit 0),   -- 2924
      .assign "cur" (.var "start"),   -- 2925
      .assign "nl" (.lit 0),   -- 2926
      .choose "wk" (.lit 2),   -- 2927
      .br (.ne (.var "wk") (.lit 0)) 2941,   -- 2928
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2929
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2930
      .br (.ne (.var "sn") (.var "ov")) 2935,   -- 2931
      .assign "ov" (.var "sn"),   -- 2932
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2933
      .jmp 2931,   -- 2934
      .br (.eq (.var "ov") (.lit 1)) 2938,   -- 2935
      .prim "vnode_release(cur)",   -- 2936
      .jmp 2938,   -- 2937
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2938
      .assign "cur" (.var "root"),   -- 2939
      .jmp 2941,   -- 2940
      .br .tt 3155,   -- 2941
      .choose "wk" (.lit 5),   -- 2942
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2980,   -- 2943
      .choose "lnk" (.lit 4),   -- 2944
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2945
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 2950,   -- 2946
      .choose "lnk" (.lit 4),   -- 2947
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2948
      .jmp 2946,   -- 2949
      .assign "stk" (.var "sq"),   -- 2950
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 2970,   -- 2951
      .choose "nd" (.lit 2),   -- 2952
      .br (.ne (.var "nd") (.lit 0)) 2966,   -- 2953
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2954
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2955
      .br (.ne (.var "sn") (.var "ov")) 2960,   -- 2956
      .assign "ov" (.var "sn"),   -- 2957
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2958
      .jmp 2956,   -- 2959
      .br (.eq (.var "ov") (.lit 1)) 2963,   -- 2960
      .prim "vnode_release(cur)",   -- 2961
      .jmp 2963,   -- 2962
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2963
      .jmp 3155,   -- 2964
      .jmp 2969,   -- 2965
      .assign "w" (.var "cur"),   -- 2966
      .assign "r" (.lit 0),   -- 2967
      .jmp 3155,   -- 2968
      .jmp 2979,   -- 2969
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 2970
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2971
      .br (.ne (.var "sn") (.var "ov")) 2976,   -- 2972
      .assign "ov" (.var "sn"),   -- 2973
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2974
      .jmp 2972,   -- 2975
      .br (.eq (.var "ov") (.lit 1)) 2979,   -- 2976
      .prim "vnode_release(lnk)",   -- 2977
      .jmp 2979,   -- 2978
      .jmp 3154,   -- 2979
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2993,   -- 2980
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2981
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2982
      .br (.ne (.var "sn") (.var "ov")) 2987,   -- 2983
      .assign "ov" (.var "sn"),   -- 2984
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2985
      .jmp 2983,   -- 2986
      .br (.eq (.var "ov") (.lit 1)) 2990,   -- 2987
      .prim "vnode_release(cur)",   -- 2988
      .jmp 2990,   -- 2989
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2990
      .jmp 3155,   -- 2991
      .jmp 2993,   -- 2992
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 3006,   -- 2993
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2994
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2995
      .br (.ne (.var "sn") (.var "ov")) 3000,   -- 2996
      .assign "ov" (.var "sn"),   -- 2997
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2998
      .jmp 2996,   -- 2999
      .br (.eq (.var "ov") (.lit 1)) 3003,   -- 3000
      .prim "vnode_release(cur)",   -- 3001
      .jmp 3003,   -- 3002
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3003
      .jmp 3155,   -- 3004
      .jmp 3006,   -- 3005
      .assign "dir" (.var "cur"),   -- 3006
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 3007
      .choose "sk" (.lit 4),   -- 3008
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 3022,   -- 3009
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3010
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3011
      .br (.ne (.var "sn") (.var "ov")) 3016,   -- 3012
      .assign "ov" (.var "sn"),   -- 3013
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3014
      .jmp 3012,   -- 3015
      .br (.eq (.var "ov") (.lit 1)) 3019,   -- 3016
      .prim "vnode_release(dir)",   -- 3017
      .jmp 3019,   -- 3018
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3019
      .jmp 3089,   -- 3020
      .jmp 3022,   -- 3021
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 3027,   -- 3022
      .assign "w" (.var "dir"),   -- 3023
      .assign "r" (.lit 0),   -- 3024
      .jmp 3089,   -- 3025
      .jmp 3027,   -- 3026
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 3051,   -- 3027
      .choose "m" (.lit 3),   -- 3028
      .br (.ne (.var "m") (.sym "NULL" 0)) 3050,   -- 3029
      .choose "x" (.lit 4),   -- 3030
      .br (.ne (.var "x") (.sym "NULL" 0)) 3034,   -- 3031
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3032
      .jmp 3034,   -- 3033
      .assign "c" (.var "x"),   -- 3034
      .br (.ne (.var "c") (.sym "NULL" 0)) 3048,   -- 3035
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3036
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3037
      .br (.ne (.var "sn") (.var "ov")) 3042,   -- 3038
      .assign "ov" (.var "sn"),   -- 3039
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3040
      .jmp 3038,   -- 3041
      .br (.eq (.var "ov") (.lit 1)) 3045,   -- 3042
      .prim "vnode_release(dir)",   -- 3043
      .jmp 3045,   -- 3044
      .assign "dir" (.var "c"),   -- 3045
      .choose "m" (.lit 3),   -- 3046
      .jmp 3049,   -- 3047
      .assign "m" (.sym "NULL" 0),   -- 3048
      .jmp 3029,   -- 3049
      .jmp 3051,   -- 3050
      .choose "w" (.lit 4),   -- 3051
      .br (.ne (.var "w") (.lit 0)) 3056,   -- 3052
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 3053
      .assign "r" (.lit 0),   -- 3054
      .jmp 3057,   -- 3055
      .assign "r" (.lit 1),   -- 3056
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3057
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3058
      .br (.ne (.var "sn") (.var "ov")) 3063,   -- 3059
      .assign "ov" (.var "sn"),   -- 3060
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3061
      .jmp 3059,   -- 3062
      .br (.eq (.var "ov") (.lit 1)) 3066,   -- 3063
      .prim "vnode_release(dir)",   -- 3064
      .jmp 3066,   -- 3065
      .br (.ne (.var "r") (.lit 0)) 3069,   -- 3066
      .jmp 3089,   -- 3067
      .jmp 3069,   -- 3068
      .choose "m" (.lit 3),   -- 3069
      .br (.ne (.var "m") (.sym "NULL" 0)) 3089,   -- 3070
      .choose "x" (.lit 4),   -- 3071
      .br (.ne (.var "x") (.sym "NULL" 0)) 3075,   -- 3072
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3073
      .jmp 3075,   -- 3074
      .assign "c" (.var "x"),   -- 3075
      .br (.ne (.var "c") (.sym "NULL" 0)) 3088,   -- 3076
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3077
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3078
      .br (.ne (.var "sn") (.var "ov")) 3083,   -- 3079
      .assign "ov" (.var "sn"),   -- 3080
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3081
      .jmp 3079,   -- 3082
      .br (.eq (.var "ov") (.lit 1)) 3086,   -- 3083
      .prim "vnode_release(w)",   -- 3084
      .jmp 3086,   -- 3085
      .assign "w" (.var "c"),   -- 3086
      .jmp 3088,   -- 3087
      .jmp 3089,   -- 3088
      .br (.ne (.var "r") (.lit 0)) 3101,   -- 3089
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3090
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3091
      .br (.ne (.var "sn") (.var "ov")) 3096,   -- 3092
      .assign "ov" (.var "sn"),   -- 3093
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3094
      .jmp 3092,   -- 3095
      .br (.eq (.var "ov") (.lit 1)) 3099,   -- 3096
      .prim "vnode_release(cur)",   -- 3097
      .jmp 3099,   -- 3098
      .jmp 3155,   -- 3099
      .jmp 3101,   -- 3100
      .choose "fol" (.lit 2),   -- 3101
      .br (.ne (.var "fol") (.lit 0)) 3144,   -- 3102
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 3103
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 3126,   -- 3104
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3105
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3106
      .br (.ne (.var "sn") (.var "ov")) 3111,   -- 3107
      .assign "ov" (.var "sn"),   -- 3108
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3109
      .jmp 3107,   -- 3110
      .br (.eq (.var "ov") (.lit 1)) 3114,   -- 3111
      .prim "vnode_release(w)",   -- 3112
      .jmp 3114,   -- 3113
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3114
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3115
      .br (.ne (.var "sn") (.var "ov")) 3120,   -- 3116
      .assign "ov" (.var "sn"),   -- 3117
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3118
      .jmp 3116,   -- 3119
      .br (.eq (.var "ov") (.lit 1)) 3123,   -- 3120
      .prim "vnode_release(cur)",   -- 3121
      .jmp 3123,   -- 3122
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 3123
      .jmp 3155,   -- 3124
      .jmp 3126,   -- 3125
      .br (.lt (.lit 3) (.var "w")) 3128,   -- 3126
      .jmp 3126,   -- 3127
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 3128
      .choose "wk" (.lit 2),   -- 3129
      .br (.ne (.var "wk") (.lit 0)) 3143,   -- 3130
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3131
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3132
      .br (.ne (.var "sn") (.var "ov")) 3137,   -- 3133
      .assign "ov" (.var "sn"),   -- 3134
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3135
      .jmp 3133,   -- 3136
      .br (.eq (.var "ov") (.lit 1)) 3140,   -- 3137
      .prim "vnode_release(cur)",   -- 3138
      .jmp 3140,   -- 3139
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3140
      .assign "cur" (.var "root"),   -- 3141
      .jmp 3143,   -- 3142
      .jmp 3154,   -- 3143
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3144
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3145
      .br (.ne (.var "sn") (.var "ov")) 3150,   -- 3146
      .assign "ov" (.var "sn"),   -- 3147
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3148
      .jmp 3146,   -- 3149
      .br (.eq (.var "ov") (.lit 1)) 3153,   -- 3150
      .prim "vnode_release(cur)",   -- 3151
      .jmp 3153,   -- 3152
      .assign "cur" (.var "w"),   -- 3153
      .jmp 2941,   -- 3154
      .br .tt 3176,   -- 3155
      .choose "lnk" (.lit 4),   -- 3156
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3157
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 3162,   -- 3158
      .choose "lnk" (.lit 4),   -- 3159
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3160
      .jmp 3158,   -- 3161
      .assign "stk" (.var "sq"),   -- 3162
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 3166,   -- 3163
      .jmp 3176,   -- 3164
      .jmp 3166,   -- 3165
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 3166
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3167
      .br (.ne (.var "sn") (.var "ov")) 3172,   -- 3168
      .assign "ov" (.var "sn"),   -- 3169
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3170
      .jmp 3168,   -- 3171
      .br (.eq (.var "ov") (.lit 1)) 3175,   -- 3172
      .prim "vnode_release(lnk)",   -- 3173
      .jmp 3175,   -- 3174
      .jmp 3155,   -- 3175
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3176
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3177
      .br (.ne (.var "sn") (.var "ov")) 3182,   -- 3178
      .assign "ov" (.var "sn"),   -- 3179
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3180
      .jmp 3178,   -- 3181
      .br (.eq (.var "ov") (.lit 1)) 3185,   -- 3182
      .prim "vnode_release(root)",   -- 3183
      .jmp 3185,   -- 3184
      .jmp 3187,   -- 3185
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3186
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 3187
      .assign "t_" (.lit 0),   -- 3188
      .br (.eq (.var "r") (.lit 0)) 3192,   -- 3189
      .assign "hv" (.var "w"),   -- 3190
      .jmp 3192,   -- 3191
      .assign "h_" (.lit 0),   -- 3192
      .assign "h_" (.lit 0),   -- 3193
      .assign "h_" (.lit 0),   -- 3194
      .jmp 3612,   -- 3195
      .assign "g_" (.lit 0),   -- 3196
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 3200,   -- 3197
      .assign "cr" (.lit 0),   -- 3198
      .jmp 3298,   -- 3199
      .assign "op" (.lit 7),   -- 3200
      .br (.eq (.var "hf") (.lit 0)) 3212,   -- 3201
      .choose "mf" (.lit 3),   -- 3202
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 3203
      .load "e" (Ref.at "fext" (.var "mf")),   -- 3204
      .br (.ne (.var "e") (.lit 0)) 3211,   -- 3205
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 3206
      .br (.eq (.var "ok") (.var "e")) 3210,   -- 3207
      .assign "hf" (.var "mf"),   -- 3208
      .jmp 3210,   -- 3209
      .jmp 3211,   -- 3210
      .jmp 3212,   -- 3211
      .assign "h_" (.lit 0),   -- 3212
      .assign "h_" (.lit 0),   -- 3213
      .assign "h_" (.lit 0),   -- 3214
      .assign "op" (.lit 6),   -- 3215
      .br (.ne (.var "hf") (.lit 0)) 3221,   -- 3216
      .assign "f" (.var "hf"),   -- 3217
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 3218
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 3219
      .jmp 3221,   -- 3220
      .assign "h_" (.lit 0),   -- 3221
      .assign "h_" (.lit 0),   -- 3222
      .assign "h_" (.lit 0),   -- 3223
      .assign "cf" (.var "hf"),   -- 3224
      .br (.eq (.var "cf") (.sym "NULL" 0)) 3228,   -- 3225
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3226
      .jmp 3298,   -- 3227
      .assign "cr" (.lit 0),   -- 3228
      .assign "op" (.lit 9),   -- 3229
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 3238,   -- 3230
      .assign "f" (.var "hf"),   -- 3231
      .load "x" (Ref.at "fv" (.var "f")),   -- 3232
      .br (.ne (.var "x") (.sym "NULL" 0)) 3236,   -- 3233
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3234
      .jmp 3236,   -- 3235
      .assign "hv" (.var "x"),   -- 3236
      .jmp 3238,   -- 3237
      .assign "h_" (.lit 0),   -- 3238
      .assign "h_" (.lit 0),   -- 3239
      .assign "h_" (.lit 0),   -- 3240
      .assign "cv" (.var "hv"),   -- 3241
      .br (.eq (.var "cv") (.sym "NULL" 0)) 3245,   -- 3242
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3243
      .jmp 3267,   -- 3244
      .choose "d" (.lit 2),   -- 3245
      .br (.eq (.var "d") (.lit 0)) 3266,   -- 3246
      .assign "op" (.lit 3),   -- 3247
      .br (.ne (.var "hv") (.lit 0)) 3261,   -- 3248
      .assign "v" (.var "hv"),   -- 3249
      .assign "hv" (.lit 0),   -- 3250
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3251
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3252
      .br (.ne (.var "sn") (.var "ov")) 3257,   -- 3253
      .assign "ov" (.var "sn"),   -- 3254
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3255
      .jmp 3253,   -- 3256
      .br (.eq (.var "ov") (.lit 1)) 3260,   -- 3257
      .prim "vnode_release(v)",   -- 3258
      .jmp 3260,   -- 3259
      .jmp 3261,   -- 3260
      .assign "h_" (.lit 0),   -- 3261
      .assign "h_" (.lit 0),   -- 3262
      .assign "h_" (.lit 0),   -- 3263
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3264
      .jmp 3267,   -- 3265
      .assign "g_" (.lit 0),   -- 3266
      .assign "op" (.lit 8),   -- 3267
      .br (.ne (.var "hf") (.lit 0)) 3295,   -- 3268
      .assign "f" (.var "hf"),   -- 3269
      .assign "hf" (.lit 0),   -- 3270
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 3271
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3272
      .br (.ne (.var "sn") (.var "ov")) 3277,   -- 3273
      .assign "ov" (.var "sn"),   -- 3274
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3275
      .jmp 3273,   -- 3276
      .br (.ne (.var "ov") (.lit 1)) 3280,   -- 3277
      .jmp 3294,   -- 3278
      .jmp 3280,   -- 3279
      .prim "file_release(f)",   -- 3280
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 3281
      .br (.ne (.var "x") (.sym "NULL" 0)) 3293,   -- 3282
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 3283
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3284
      .br (.ne (.var "sn") (.var "ov")) 3289,   -- 3285
      .assign "ov" (.var "sn"),   -- 3286
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3287
      .jmp 3285,   -- 3288
      .br (.eq (.var "ov") (.lit 1)) 3292,   -- 3289
      .prim "vnode_release(x)",   -- 3290
      .jmp 3292,   -- 3291
      .jmp 3293,   -- 3292
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 3293
      .jmp 3295,   -- 3294
      .assign "h_" (.lit 0),   -- 3295
      .assign "h_" (.lit 0),   -- 3296
      .assign "h_" (.lit 0),   -- 3297
      .br (.eq (.var "cr") (.lit 0)) 3612,   -- 3298
      .assign "op" (.lit 13),   -- 3299
      .assign "ls" (.var "hv"),   -- 3300
      .assign "lk" (.lit 0),   -- 3301
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 3317,   -- 3302
      .choose "root" (.lit 4),   -- 3303
      .br (.ne (.var "root") (.lit 0)) 3307,   -- 3304
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3305
      .jmp 3307,   -- 3306
      .br (.ne (.var "root") (.sym "NULL" 0)) 3316,   -- 3307
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3312,   -- 3308
      .assign "start" (.var "ls"),   -- 3309
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3310
      .jmp 3315,   -- 3311
      .choose "start" (.lit 3),   -- 3312
      .assign "start" (.add (.var "start") (.lit 1)),   -- 3313
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3314
      .jmp 3316,   -- 3315
      .jmp 3327,   -- 3316
      .choose "m" (.lit 3),   -- 3317
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3318
      .br (.ne (.var "x") (.sym "NULL" 0)) 3322,   -- 3319
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3320
      .jmp 3322,   -- 3321
      .assign "root" (.var "x"),   -- 3322
      .br (.ne (.var "root") (.sym "NULL" 0)) 3327,   -- 3323
      .assign "start" (.var "root"),   -- 3324
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3325
      .jmp 3327,   -- 3326
      .br (.ne (.var "root") (.sym "NULL" 0)) 3590,   -- 3327
      .assign "stk" (.lit 0),   -- 3328
      .assign "cur" (.var "start"),   -- 3329
      .assign "nl" (.lit 0),   -- 3330
      .choose "wk" (.lit 2),   -- 3331
      .br (.ne (.var "wk") (.lit 0)) 3345,   -- 3332
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3333
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3334
      .br (.ne (.var "sn") (.var "ov")) 3339,   -- 3335
      .assign "ov" (.var "sn"),   -- 3336
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3337
      .jmp 3335,   -- 3338
      .br (.eq (.var "ov") (.lit 1)) 3342,   -- 3339
      .prim "vnode_release(cur)",   -- 3340
      .jmp 3342,   -- 3341
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3342
      .assign "cur" (.var "root"),   -- 3343
      .jmp 3345,   -- 3344
      .br .tt 3559,   -- 3345
      .choose "wk" (.lit 5),   -- 3346
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 3384,   -- 3347
      .choose "lnk" (.lit 4),   -- 3348
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3349
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 3354,   -- 3350
      .choose "lnk" (.lit 4),   -- 3351
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3352
      .jmp 3350,   -- 3353
      .assign "stk" (.var "sq"),   -- 3354
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 3374,   -- 3355
      .choose "nd" (.lit 2),   -- 3356
      .br (.ne (.var "nd") (.lit 0)) 3370,   -- 3357
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3358
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3359
      .br (.ne (.var "sn") (.var "ov")) 3364,   -- 3360
      .assign "ov" (.var "sn"),   -- 3361
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3362
      .jmp 3360,   -- 3363
      .br (.eq (.var "ov") (.lit 1)) 3367,   -- 3364
      .prim "vnode_release(cur)",   -- 3365
      .jmp 3367,   -- 3366
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3367
      .jmp 3559,   -- 3368
      .jmp 3373,   -- 3369
      .assign "w" (.var "cur"),   -- 3370
      .assign "r" (.lit 0),   -- 3371
      .jmp 3559,   -- 3372
      .jmp 3383,   -- 3373
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 3374
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3375
      .br (.ne (.var "sn") (.var "ov")) 3380,   -- 3376
      .assign "ov" (.var "sn"),   -- 3377
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3378
      .jmp 3376,   -- 3379
      .br (.eq (.var "ov") (.lit 1)) 3383,   -- 3380
      .prim "vnode_release(lnk)",   -- 3381
      .jmp 3383,   -- 3382
      .jmp 3558,   -- 3383
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 3397,   -- 3384
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3385
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3386
      .br (.ne (.var "sn") (.var "ov")) 3391,   -- 3387
      .assign "ov" (.var "sn"),   -- 3388
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3389
      .jmp 3387,   -- 3390
      .br (.eq (.var "ov") (.lit 1)) 3394,   -- 3391
      .prim "vnode_release(cur)",   -- 3392
      .jmp 3394,   -- 3393
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 3394
      .jmp 3559,   -- 3395
      .jmp 3397,   -- 3396
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 3410,   -- 3397
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3398
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3399
      .br (.ne (.var "sn") (.var "ov")) 3404,   -- 3400
      .assign "ov" (.var "sn"),   -- 3401
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3402
      .jmp 3400,   -- 3403
      .br (.eq (.var "ov") (.lit 1)) 3407,   -- 3404
      .prim "vnode_release(cur)",   -- 3405
      .jmp 3407,   -- 3406
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3407
      .jmp 3559,   -- 3408
      .jmp 3410,   -- 3409
      .assign "dir" (.var "cur"),   -- 3410
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 3411
      .choose "sk" (.lit 4),   -- 3412
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 3426,   -- 3413
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3414
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3415
      .br (.ne (.var "sn") (.var "ov")) 3420,   -- 3416
      .assign "ov" (.var "sn"),   -- 3417
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3418
      .jmp 3416,   -- 3419
      .br (.eq (.var "ov") (.lit 1)) 3423,   -- 3420
      .prim "vnode_release(dir)",   -- 3421
      .jmp 3423,   -- 3422
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3423
      .jmp 3493,   -- 3424
      .jmp 3426,   -- 3425
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 3431,   -- 3426
      .assign "w" (.var "dir"),   -- 3427
      .assign "r" (.lit 0),   -- 3428
      .jmp 3493,   -- 3429
      .jmp 3431,   -- 3430
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 3455,   -- 3431
      .choose "m" (.lit 3),   -- 3432
      .br (.ne (.var "m") (.sym "NULL" 0)) 3454,   -- 3433
      .choose "x" (.lit 4),   -- 3434
      .br (.ne (.var "x") (.sym "NULL" 0)) 3438,   -- 3435
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3436
      .jmp 3438,   -- 3437
      .assign "c" (.var "x"),   -- 3438
      .br (.ne (.var "c") (.sym "NULL" 0)) 3452,   -- 3439
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3440
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3441
      .br (.ne (.var "sn") (.var "ov")) 3446,   -- 3442
      .assign "ov" (.var "sn"),   -- 3443
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3444
      .jmp 3442,   -- 3445
      .br (.eq (.var "ov") (.lit 1)) 3449,   -- 3446
      .prim "vnode_release(dir)",   -- 3447
      .jmp 3449,   -- 3448
      .assign "dir" (.var "c"),   -- 3449
      .choose "m" (.lit 3),   -- 3450
      .jmp 3453,   -- 3451
      .assign "m" (.sym "NULL" 0),   -- 3452
      .jmp 3433,   -- 3453
      .jmp 3455,   -- 3454
      .choose "w" (.lit 4),   -- 3455
      .br (.ne (.var "w") (.lit 0)) 3460,   -- 3456
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 3457
      .assign "r" (.lit 0),   -- 3458
      .jmp 3461,   -- 3459
      .assign "r" (.lit 1),   -- 3460
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3461
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3462
      .br (.ne (.var "sn") (.var "ov")) 3467,   -- 3463
      .assign "ov" (.var "sn"),   -- 3464
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3465
      .jmp 3463,   -- 3466
      .br (.eq (.var "ov") (.lit 1)) 3470,   -- 3467
      .prim "vnode_release(dir)",   -- 3468
      .jmp 3470,   -- 3469
      .br (.ne (.var "r") (.lit 0)) 3473,   -- 3470
      .jmp 3493,   -- 3471
      .jmp 3473,   -- 3472
      .choose "m" (.lit 3),   -- 3473
      .br (.ne (.var "m") (.sym "NULL" 0)) 3493,   -- 3474
      .choose "x" (.lit 4),   -- 3475
      .br (.ne (.var "x") (.sym "NULL" 0)) 3479,   -- 3476
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3477
      .jmp 3479,   -- 3478
      .assign "c" (.var "x"),   -- 3479
      .br (.ne (.var "c") (.sym "NULL" 0)) 3492,   -- 3480
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3481
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3482
      .br (.ne (.var "sn") (.var "ov")) 3487,   -- 3483
      .assign "ov" (.var "sn"),   -- 3484
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3485
      .jmp 3483,   -- 3486
      .br (.eq (.var "ov") (.lit 1)) 3490,   -- 3487
      .prim "vnode_release(w)",   -- 3488
      .jmp 3490,   -- 3489
      .assign "w" (.var "c"),   -- 3490
      .jmp 3492,   -- 3491
      .jmp 3493,   -- 3492
      .br (.ne (.var "r") (.lit 0)) 3505,   -- 3493
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3494
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3495
      .br (.ne (.var "sn") (.var "ov")) 3500,   -- 3496
      .assign "ov" (.var "sn"),   -- 3497
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3498
      .jmp 3496,   -- 3499
      .br (.eq (.var "ov") (.lit 1)) 3503,   -- 3500
      .prim "vnode_release(cur)",   -- 3501
      .jmp 3503,   -- 3502
      .jmp 3559,   -- 3503
      .jmp 3505,   -- 3504
      .choose "fol" (.lit 2),   -- 3505
      .br (.ne (.var "fol") (.lit 0)) 3548,   -- 3506
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 3507
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 3530,   -- 3508
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3509
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3510
      .br (.ne (.var "sn") (.var "ov")) 3515,   -- 3511
      .assign "ov" (.var "sn"),   -- 3512
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3513
      .jmp 3511,   -- 3514
      .br (.eq (.var "ov") (.lit 1)) 3518,   -- 3515
      .prim "vnode_release(w)",   -- 3516
      .jmp 3518,   -- 3517
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3518
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3519
      .br (.ne (.var "sn") (.var "ov")) 3524,   -- 3520
      .assign "ov" (.var "sn"),   -- 3521
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3522
      .jmp 3520,   -- 3523
      .br (.eq (.var "ov") (.lit 1)) 3527,   -- 3524
      .prim "vnode_release(cur)",   -- 3525
      .jmp 3527,   -- 3526
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 3527
      .jmp 3559,   -- 3528
      .jmp 3530,   -- 3529
      .br (.lt (.lit 3) (.var "w")) 3532,   -- 3530
      .jmp 3530,   -- 3531
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 3532
      .choose "wk" (.lit 2),   -- 3533
      .br (.ne (.var "wk") (.lit 0)) 3547,   -- 3534
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3535
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3536
      .br (.ne (.var "sn") (.var "ov")) 3541,   -- 3537
      .assign "ov" (.var "sn"),   -- 3538
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3539
      .jmp 3537,   -- 3540
      .br (.eq (.var "ov") (.lit 1)) 3544,   -- 3541
      .prim "vnode_release(cur)",   -- 3542
      .jmp 3544,   -- 3543
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3544
      .assign "cur" (.var "root"),   -- 3545
      .jmp 3547,   -- 3546
      .jmp 3558,   -- 3547
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3548
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3549
      .br (.ne (.var "sn") (.var "ov")) 3554,   -- 3550
      .assign "ov" (.var "sn"),   -- 3551
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3552
      .jmp 3550,   -- 3553
      .br (.eq (.var "ov") (.lit 1)) 3557,   -- 3554
      .prim "vnode_release(cur)",   -- 3555
      .jmp 3557,   -- 3556
      .assign "cur" (.var "w"),   -- 3557
      .jmp 3345,   -- 3558
      .br .tt 3580,   -- 3559
      .choose "lnk" (.lit 4),   -- 3560
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3561
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 3566,   -- 3562
      .choose "lnk" (.lit 4),   -- 3563
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3564
      .jmp 3562,   -- 3565
      .assign "stk" (.var "sq"),   -- 3566
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 3570,   -- 3567
      .jmp 3580,   -- 3568
      .jmp 3570,   -- 3569
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 3570
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3571
      .br (.ne (.var "sn") (.var "ov")) 3576,   -- 3572
      .assign "ov" (.var "sn"),   -- 3573
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3574
      .jmp 3572,   -- 3575
      .br (.eq (.var "ov") (.lit 1)) 3579,   -- 3576
      .prim "vnode_release(lnk)",   -- 3577
      .jmp 3579,   -- 3578
      .jmp 3559,   -- 3579
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3580
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3581
      .br (.ne (.var "sn") (.var "ov")) 3586,   -- 3582
      .assign "ov" (.var "sn"),   -- 3583
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3584
      .jmp 3582,   -- 3585
      .br (.eq (.var "ov") (.lit 1)) 3589,   -- 3586
      .prim "vnode_release(root)",   -- 3587
      .jmp 3589,   -- 3588
      .jmp 3591,   -- 3589
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3590
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 3591
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3605,   -- 3592
      .assign "v" (.var "hv"),   -- 3593
      .assign "hv" (.lit 0),   -- 3594
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3595
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3596
      .br (.ne (.var "sn") (.var "ov")) 3601,   -- 3597
      .assign "ov" (.var "sn"),   -- 3598
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3599
      .jmp 3597,   -- 3600
      .br (.eq (.var "ov") (.lit 1)) 3604,   -- 3601
      .prim "vnode_release(v)",   -- 3602
      .jmp 3604,   -- 3603
      .jmp 3605,   -- 3604
      .br (.eq (.var "r") (.lit 0)) 3608,   -- 3605
      .assign "hv" (.var "w"),   -- 3606
      .jmp 3608,   -- 3607
      .assign "h_" (.lit 0),   -- 3608
      .assign "h_" (.lit 0),   -- 3609
      .assign "h_" (.lit 0),   -- 3610
      .jmp 3612,   -- 3611
      .assign "cv" (.var "hv"),   -- 3612
      .br (.ne (.var "cv") (.sym "NULL" 0)) 3633,   -- 3613
      .choose "cr" (.lit 18446744073709551616),   -- 3614
      .assign "op" (.lit 3),   -- 3615
      .br (.ne (.var "hv") (.lit 0)) 3629,   -- 3616
      .assign "v" (.var "hv"),   -- 3617
      .assign "hv" (.lit 0),   -- 3618
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3619
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3620
      .br (.ne (.var "sn") (.var "ov")) 3625,   -- 3621
      .assign "ov" (.var "sn"),   -- 3622
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3623
      .jmp 3621,   -- 3624
      .br (.eq (.var "ov") (.lit 1)) 3628,   -- 3625
      .prim "vnode_release(v)",   -- 3626
      .jmp 3628,   -- 3627
      .jmp 3629,   -- 3628
      .assign "h_" (.lit 0),   -- 3629
      .assign "h_" (.lit 0),   -- 3630
      .assign "h_" (.lit 0),   -- 3631
      .jmp 3633,   -- 3632
      .jmp 5595,   -- 3633
      .br (.eq (.var "kind") (.lit 3)) 4023,   -- 3634
      .choose "fs" (.lit 2),   -- 3635
      .br (.eq (.var "fs") (.sym "NULL" 0)) 3639,   -- 3636
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 3637
      .jmp 4022,   -- 3638
      .assign "op" (.lit 13),   -- 3639
      .assign "ls" (.var "hv"),   -- 3640
      .assign "lk" (.lit 0),   -- 3641
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 3657,   -- 3642
      .choose "root" (.lit 4),   -- 3643
      .br (.ne (.var "root") (.lit 0)) 3647,   -- 3644
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3645
      .jmp 3647,   -- 3646
      .br (.ne (.var "root") (.sym "NULL" 0)) 3656,   -- 3647
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3652,   -- 3648
      .assign "start" (.var "ls"),   -- 3649
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3650
      .jmp 3655,   -- 3651
      .choose "start" (.lit 3),   -- 3652
      .assign "start" (.add (.var "start") (.lit 1)),   -- 3653
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3654
      .jmp 3656,   -- 3655
      .jmp 3667,   -- 3656
      .choose "m" (.lit 3),   -- 3657
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3658
      .br (.ne (.var "x") (.sym "NULL" 0)) 3662,   -- 3659
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3660
      .jmp 3662,   -- 3661
      .assign "root" (.var "x"),   -- 3662
      .br (.ne (.var "root") (.sym "NULL" 0)) 3667,   -- 3663
      .assign "start" (.var "root"),   -- 3664
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3665
      .jmp 3667,   -- 3666
      .br (.ne (.var "root") (.sym "NULL" 0)) 3930,   -- 3667
      .assign "stk" (.lit 0),   -- 3668
      .assign "cur" (.var "start"),   -- 3669
      .assign "nl" (.lit 0),   -- 3670
      .choose "wk" (.lit 2),   -- 3671
      .br (.ne (.var "wk") (.lit 0)) 3685,   -- 3672
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3673
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3674
      .br (.ne (.var "sn") (.var "ov")) 3679,   -- 3675
      .assign "ov" (.var "sn"),   -- 3676
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3677
      .jmp 3675,   -- 3678
      .br (.eq (.var "ov") (.lit 1)) 3682,   -- 3679
      .prim "vnode_release(cur)",   -- 3680
      .jmp 3682,   -- 3681
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3682
      .assign "cur" (.var "root"),   -- 3683
      .jmp 3685,   -- 3684
      .br .tt 3899,   -- 3685
      .choose "wk" (.lit 5),   -- 3686
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 3724,   -- 3687
      .choose "lnk" (.lit 4),   -- 3688
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3689
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 3694,   -- 3690
      .choose "lnk" (.lit 4),   -- 3691
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3692
      .jmp 3690,   -- 3693
      .assign "stk" (.var "sq"),   -- 3694
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 3714,   -- 3695
      .choose "nd" (.lit 2),   -- 3696
      .br (.ne (.var "nd") (.lit 0)) 3710,   -- 3697
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3698
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3699
      .br (.ne (.var "sn") (.var "ov")) 3704,   -- 3700
      .assign "ov" (.var "sn"),   -- 3701
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3702
      .jmp 3700,   -- 3703
      .br (.eq (.var "ov") (.lit 1)) 3707,   -- 3704
      .prim "vnode_release(cur)",   -- 3705
      .jmp 3707,   -- 3706
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3707
      .jmp 3899,   -- 3708
      .jmp 3713,   -- 3709
      .assign "w" (.var "cur"),   -- 3710
      .assign "r" (.lit 0),   -- 3711
      .jmp 3899,   -- 3712
      .jmp 3723,   -- 3713
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 3714
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3715
      .br (.ne (.var "sn") (.var "ov")) 3720,   -- 3716
      .assign "ov" (.var "sn"),   -- 3717
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3718
      .jmp 3716,   -- 3719
      .br (.eq (.var "ov") (.lit 1)) 3723,   -- 3720
      .prim "vnode_release(lnk)",   -- 3721
      .jmp 3723,   -- 3722
      .jmp 3898,   -- 3723
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 3737,   -- 3724
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3725
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3726
      .br (.ne (.var "sn") (.var "ov")) 3731,   -- 3727
      .assign "ov" (.var "sn"),   -- 3728
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3729
      .jmp 3727,   -- 3730
      .br (.eq (.var "ov") (.lit 1)) 3734,   -- 3731
      .prim "vnode_release(cur)",   -- 3732
      .jmp 3734,   -- 3733
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 3734
      .jmp 3899,   -- 3735
      .jmp 3737,   -- 3736
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 3750,   -- 3737
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3738
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3739
      .br (.ne (.var "sn") (.var "ov")) 3744,   -- 3740
      .assign "ov" (.var "sn"),   -- 3741
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3742
      .jmp 3740,   -- 3743
      .br (.eq (.var "ov") (.lit 1)) 3747,   -- 3744
      .prim "vnode_release(cur)",   -- 3745
      .jmp 3747,   -- 3746
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3747
      .jmp 3899,   -- 3748
      .jmp 3750,   -- 3749
      .assign "dir" (.var "cur"),   -- 3750
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 3751
      .choose "sk" (.lit 4),   -- 3752
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 3766,   -- 3753
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3754
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3755
      .br (.ne (.var "sn") (.var "ov")) 3760,   -- 3756
      .assign "ov" (.var "sn"),   -- 3757
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3758
      .jmp 3756,   -- 3759
      .br (.eq (.var "ov") (.lit 1)) 3763,   -- 3760
      .prim "vnode_release(dir)",   -- 3761
      .jmp 3763,   -- 3762
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3763
      .jmp 3833,   -- 3764
      .jmp 3766,   -- 3765
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 3771,   -- 3766
      .assign "w" (.var "dir"),   -- 3767
      .assign "r" (.lit 0),   -- 3768
      .jmp 3833,   -- 3769
      .jmp 3771,   -- 3770
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 3795,   -- 3771
      .choose "m" (.lit 3),   -- 3772
      .br (.ne (.var "m") (.sym "NULL" 0)) 3794,   -- 3773
      .choose "x" (.lit 4),   -- 3774
      .br (.ne (.var "x") (.sym "NULL" 0)) 3778,   -- 3775
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3776
      .jmp 3778,   -- 3777
      .assign "c" (.var "x"),   -- 3778
      .br (.ne (.var "c") (.sym "NULL" 0)) 3792,   -- 3779
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3780
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3781
      .br (.ne (.var "sn") (.var "ov")) 3786,   -- 3782
      .assign "ov" (.var "sn"),   -- 3783
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3784
      .jmp 3782,   -- 3785
      .br (.eq (.var "ov") (.lit 1)) 3789,   -- 3786
      .prim "vnode_release(dir)",   -- 3787
      .jmp 3789,   -- 3788
      .assign "dir" (.var "c"),   -- 3789
      .choose "m" (.lit 3),   -- 3790
      .jmp 3793,   -- 3791
      .assign "m" (.sym "NULL" 0),   -- 3792
      .jmp 3773,   -- 3793
      .jmp 3795,   -- 3794
      .choose "w" (.lit 4),   -- 3795
      .br (.ne (.var "w") (.lit 0)) 3800,   -- 3796
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 3797
      .assign "r" (.lit 0),   -- 3798
      .jmp 3801,   -- 3799
      .assign "r" (.lit 1),   -- 3800
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3801
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3802
      .br (.ne (.var "sn") (.var "ov")) 3807,   -- 3803
      .assign "ov" (.var "sn"),   -- 3804
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3805
      .jmp 3803,   -- 3806
      .br (.eq (.var "ov") (.lit 1)) 3810,   -- 3807
      .prim "vnode_release(dir)",   -- 3808
      .jmp 3810,   -- 3809
      .br (.ne (.var "r") (.lit 0)) 3813,   -- 3810
      .jmp 3833,   -- 3811
      .jmp 3813,   -- 3812
      .choose "m" (.lit 3),   -- 3813
      .br (.ne (.var "m") (.sym "NULL" 0)) 3833,   -- 3814
      .choose "x" (.lit 4),   -- 3815
      .br (.ne (.var "x") (.sym "NULL" 0)) 3819,   -- 3816
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3817
      .jmp 3819,   -- 3818
      .assign "c" (.var "x"),   -- 3819
      .br (.ne (.var "c") (.sym "NULL" 0)) 3832,   -- 3820
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3821
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3822
      .br (.ne (.var "sn") (.var "ov")) 3827,   -- 3823
      .assign "ov" (.var "sn"),   -- 3824
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3825
      .jmp 3823,   -- 3826
      .br (.eq (.var "ov") (.lit 1)) 3830,   -- 3827
      .prim "vnode_release(w)",   -- 3828
      .jmp 3830,   -- 3829
      .assign "w" (.var "c"),   -- 3830
      .jmp 3832,   -- 3831
      .jmp 3833,   -- 3832
      .br (.ne (.var "r") (.lit 0)) 3845,   -- 3833
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3834
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3835
      .br (.ne (.var "sn") (.var "ov")) 3840,   -- 3836
      .assign "ov" (.var "sn"),   -- 3837
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3838
      .jmp 3836,   -- 3839
      .br (.eq (.var "ov") (.lit 1)) 3843,   -- 3840
      .prim "vnode_release(cur)",   -- 3841
      .jmp 3843,   -- 3842
      .jmp 3899,   -- 3843
      .jmp 3845,   -- 3844
      .choose "fol" (.lit 2),   -- 3845
      .br (.ne (.var "fol") (.lit 0)) 3888,   -- 3846
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 3847
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 3870,   -- 3848
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3849
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3850
      .br (.ne (.var "sn") (.var "ov")) 3855,   -- 3851
      .assign "ov" (.var "sn"),   -- 3852
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3853
      .jmp 3851,   -- 3854
      .br (.eq (.var "ov") (.lit 1)) 3858,   -- 3855
      .prim "vnode_release(w)",   -- 3856
      .jmp 3858,   -- 3857
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3858
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3859
      .br (.ne (.var "sn") (.var "ov")) 3864,   -- 3860
      .assign "ov" (.var "sn"),   -- 3861
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3862
      .jmp 3860,   -- 3863
      .br (.eq (.var "ov") (.lit 1)) 3867,   -- 3864
      .prim "vnode_release(cur)",   -- 3865
      .jmp 3867,   -- 3866
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 3867
      .jmp 3899,   -- 3868
      .jmp 3870,   -- 3869
      .br (.lt (.lit 3) (.var "w")) 3872,   -- 3870
      .jmp 3870,   -- 3871
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 3872
      .choose "wk" (.lit 2),   -- 3873
      .br (.ne (.var "wk") (.lit 0)) 3887,   -- 3874
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3875
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3876
      .br (.ne (.var "sn") (.var "ov")) 3881,   -- 3877
      .assign "ov" (.var "sn"),   -- 3878
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3879
      .jmp 3877,   -- 3880
      .br (.eq (.var "ov") (.lit 1)) 3884,   -- 3881
      .prim "vnode_release(cur)",   -- 3882
      .jmp 3884,   -- 3883
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3884
      .assign "cur" (.var "root"),   -- 3885
      .jmp 3887,   -- 3886
      .jmp 3898,   -- 3887
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3888
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3889
      .br (.ne (.var "sn") (.var "ov")) 3894,   -- 3890
      .assign "ov" (.var "sn"),   -- 3891
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3892
      .jmp 3890,   -- 3893
      .br (.eq (.var "ov") (.lit 1)) 3897,   -- 3894
      .prim "vnode_release(cur)",   -- 3895
      .jmp 3897,   -- 3896
      .assign "cur" (.var "w"),   -- 3897
      .jmp 3685,   -- 3898
      .br .tt 3920,   -- 3899
      .choose "lnk" (.lit 4),   -- 3900
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3901
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 3906,   -- 3902
      .choose "lnk" (.lit 4),   -- 3903
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3904
      .jmp 3902,   -- 3905
      .assign "stk" (.var "sq"),   -- 3906
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 3910,   -- 3907
      .jmp 3920,   -- 3908
      .jmp 3910,   -- 3909
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 3910
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3911
      .br (.ne (.var "sn") (.var "ov")) 3916,   -- 3912
      .assign "ov" (.var "sn"),   -- 3913
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3914
      .jmp 3912,   -- 3915
      .br (.eq (.var "ov") (.lit 1)) 3919,   -- 3916
      .prim "vnode_release(lnk)",   -- 3917
      .jmp 3919,   -- 3918
      .jmp 3899,   -- 3919
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3920
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3921
      .br (.ne (.var "sn") (.var "ov")) 3926,   -- 3922
      .assign "ov" (.var "sn"),   -- 3923
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3924
      .jmp 3922,   -- 3925
      .br (.eq (.var "ov") (.lit 1)) 3929,   -- 3926
      .prim "vnode_release(root)",   -- 3927
      .jmp 3929,   -- 3928
      .jmp 3931,   -- 3929
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3930
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 3931
      .assign "t_" (.lit 0),   -- 3932
      .br (.eq (.var "r") (.lit 0)) 3936,   -- 3933
      .assign "hv" (.var "w"),   -- 3934
      .jmp 3936,   -- 3935
      .assign "h_" (.lit 0),   -- 3936
      .assign "h_" (.lit 0),   -- 3937
      .assign "h_" (.lit 0),   -- 3938
      .assign "cv" (.var "hv"),   -- 3939
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 4022,   -- 3940
      .choose "cok" (.lit 2),   -- 3941
      .br (.eq (.var "cok") (.lit 0)) 3962,   -- 3942
      .assign "op" (.lit 3),   -- 3943
      .br (.ne (.var "hv") (.lit 0)) 3957,   -- 3944
      .assign "v" (.var "hv"),   -- 3945
      .assign "hv" (.lit 0),   -- 3946
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3947
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3948
      .br (.ne (.var "sn") (.var "ov")) 3953,   -- 3949
      .assign "ov" (.var "sn"),   -- 3950
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3951
      .jmp 3949,   -- 3952
      .br (.eq (.var "ov") (.lit 1)) 3956,   -- 3953
      .prim "vnode_release(v)",   -- 3954
      .jmp 3956,   -- 3955
      .jmp 3957,   -- 3956
      .assign "h_" (.lit 0),   -- 3957
      .assign "h_" (.lit 0),   -- 3958
      .assign "h_" (.lit 0),   -- 3959
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3960
      .jmp 4021,   -- 3961
      .assign "op" (.lit 1),   -- 3962
      .br (.ne (.var "hv") (.lit 0)) 3968,   -- 3963
      .assign "v" (.var "hv"),   -- 3964
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 3965
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 3966
      .jmp 3968,   -- 3967
      .assign "h_" (.lit 0),   -- 3968
      .assign "h_" (.lit 0),   -- 3969
      .assign "h_" (.lit 0),   -- 3970
      .assign "op" (.lit 3),   -- 3971
      .br (.ne (.var "hv") (.lit 0)) 3985,   -- 3972
      .assign "v" (.var "hv"),   -- 3973
      .assign "hv" (.lit 0),   -- 3974
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3975
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3976
      .br (.ne (.var "sn") (.var "ov")) 3981,   -- 3977
      .assign "ov" (.var "sn"),   -- 3978
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3979
      .jmp 3977,   -- 3980
      .br (.eq (.var "ov") (.lit 1)) 3984,   -- 3981
      .prim "vnode_release(v)",   -- 3982
      .jmp 3984,   -- 3983
      .jmp 3985,   -- 3984
      .assign "h_" (.lit 0),   -- 3985
      .assign "h_" (.lit 0),   -- 3986
      .assign "h_" (.lit 0),   -- 3987
      .assign "op" (.lit 2),   -- 3988
      .br (.eq (.var "hv") (.lit 0)) 4000,   -- 3989
      .choose "mv" (.lit 3),   -- 3990
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 3991
      .load "e" (Ref.at "ext" (.var "mv")),   -- 3992
      .br (.ne (.var "e") (.lit 0)) 3999,   -- 3993
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 3994
      .br (.eq (.var "ok") (.var "e")) 3998,   -- 3995
      .assign "hv" (.var "mv"),   -- 3996
      .jmp 3998,   -- 3997
      .jmp 3999,   -- 3998
      .jmp 4000,   -- 3999
      .assign "h_" (.lit 0),   -- 4000
      .assign "h_" (.lit 0),   -- 4001
      .assign "h_" (.lit 0),   -- 4002
      .assign "op" (.lit 3),   -- 4003
      .br (.ne (.var "hv") (.lit 0)) 4017,   -- 4004
      .assign "v" (.var "hv"),   -- 4005
      .assign "hv" (.lit 0),   -- 4006
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 4007
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4008
      .br (.ne (.var "sn") (.var "ov")) 4013,   -- 4009
      .assign "ov" (.var "sn"),   -- 4010
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4011
      .jmp 4009,   -- 4012
      .br (.eq (.var "ov") (.lit 1)) 4016,   -- 4013
      .prim "vnode_release(v)",   -- 4014
      .jmp 4016,   -- 4015
      .jmp 4017,   -- 4016
      .assign "h_" (.lit 0),   -- 4017
      .assign "h_" (.lit 0),   -- 4018
      .assign "h_" (.lit 0),   -- 4019
      .assign "cr" (.lit 0),   -- 4020
      .jmp 4022,   -- 4021
      .jmp 5595,   -- 4022
      .br (.eq (.var "kind") (.lit 4)) 5377,   -- 4023
      .prim "(void)mode",   -- 4024
      .choose "t" (.lit 2),   -- 4025
      .br (.eq (.var "t") (.sym "NULL" 0)) 4029,   -- 4026
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 4027
      .jmp 5376,   -- 4028
      .choose "ce" (.lit 2),   -- 4029
      .br (.ne (.var "ce") (.lit 0)) 4415,   -- 4030
      .choose "a" (.lit 2),   -- 4031
      .br (.eq (.var "a") (.lit 0)) 4035,   -- 4032
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 4033
      .jmp 4414,   -- 4034
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 4337,   -- 4035
      .assign "op" (.lit 13),   -- 4036
      .assign "ls" (.var "hv"),   -- 4037
      .assign "lk" (.lit 0),   -- 4038
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 4054,   -- 4039
      .choose "root" (.lit 4),   -- 4040
      .br (.ne (.var "root") (.lit 0)) 4044,   -- 4041
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4042
      .jmp 4044,   -- 4043
      .br (.ne (.var "root") (.sym "NULL" 0)) 4053,   -- 4044
      .br (.ne (.var "ls") (.sym "NULL" 0)) 4049,   -- 4045
      .assign "start" (.var "ls"),   -- 4046
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4047
      .jmp 4052,   -- 4048
      .choose "start" (.lit 3),   -- 4049
      .assign "start" (.add (.var "start") (.lit 1)),   -- 4050
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4051
      .jmp 4053,   -- 4052
      .jmp 4064,   -- 4053
      .choose "m" (.lit 3),   -- 4054
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4055
      .br (.ne (.var "x") (.sym "NULL" 0)) 4059,   -- 4056
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4057
      .jmp 4059,   -- 4058
      .assign "root" (.var "x"),   -- 4059
      .br (.ne (.var "root") (.sym "NULL" 0)) 4064,   -- 4060
      .assign "start" (.var "root"),   -- 4061
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4062
      .jmp 4064,   -- 4063
      .br (.ne (.var "root") (.sym "NULL" 0)) 4327,   -- 4064
      .assign "stk" (.lit 0),   -- 4065
      .assign "cur" (.var "start"),   -- 4066
      .assign "nl" (.lit 0),   -- 4067
      .choose "wk" (.lit 2),   -- 4068
      .br (.ne (.var "wk") (.lit 0)) 4082,   -- 4069
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4070
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4071
      .br (.ne (.var "sn") (.var "ov")) 4076,   -- 4072
      .assign "ov" (.var "sn"),   -- 4073
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4074
      .jmp 4072,   -- 4075
      .br (.eq (.var "ov") (.lit 1)) 4079,   -- 4076
      .prim "vnode_release(cur)",   -- 4077
      .jmp 4079,   -- 4078
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4079
      .assign "cur" (.var "root"),   -- 4080
      .jmp 4082,   -- 4081
      .br .tt 4296,   -- 4082
      .choose "wk" (.lit 5),   -- 4083
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 4121,   -- 4084
      .choose "lnk" (.lit 4),   -- 4085
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4086
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 4091,   -- 4087
      .choose "lnk" (.lit 4),   -- 4088
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4089
      .jmp 4087,   -- 4090
      .assign "stk" (.var "sq"),   -- 4091
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 4111,   -- 4092
      .choose "nd" (.lit 2),   -- 4093
      .br (.ne (.var "nd") (.lit 0)) 4107,   -- 4094
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4095
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4096
      .br (.ne (.var "sn") (.var "ov")) 4101,   -- 4097
      .assign "ov" (.var "sn"),   -- 4098
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4099
      .jmp 4097,   -- 4100
      .br (.eq (.var "ov") (.lit 1)) 4104,   -- 4101
      .prim "vnode_release(cur)",   -- 4102
      .jmp 4104,   -- 4103
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4104
      .jmp 4296,   -- 4105
      .jmp 4110,   -- 4106
      .assign "w" (.var "cur"),   -- 4107
      .assign "r" (.lit 0),   -- 4108
      .jmp 4296,   -- 4109
      .jmp 4120,   -- 4110
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 4111
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4112
      .br (.ne (.var "sn") (.var "ov")) 4117,   -- 4113
      .assign "ov" (.var "sn"),   -- 4114
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4115
      .jmp 4113,   -- 4116
      .br (.eq (.var "ov") (.lit 1)) 4120,   -- 4117
      .prim "vnode_release(lnk)",   -- 4118
      .jmp 4120,   -- 4119
      .jmp 4295,   -- 4120
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 4134,   -- 4121
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4122
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4123
      .br (.ne (.var "sn") (.var "ov")) 4128,   -- 4124
      .assign "ov" (.var "sn"),   -- 4125
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4126
      .jmp 4124,   -- 4127
      .br (.eq (.var "ov") (.lit 1)) 4131,   -- 4128
      .prim "vnode_release(cur)",   -- 4129
      .jmp 4131,   -- 4130
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 4131
      .jmp 4296,   -- 4132
      .jmp 4134,   -- 4133
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 4147,   -- 4134
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4135
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4136
      .br (.ne (.var "sn") (.var "ov")) 4141,   -- 4137
      .assign "ov" (.var "sn"),   -- 4138
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4139
      .jmp 4137,   -- 4140
      .br (.eq (.var "ov") (.lit 1)) 4144,   -- 4141
      .prim "vnode_release(cur)",   -- 4142
      .jmp 4144,   -- 4143
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4144
      .jmp 4296,   -- 4145
      .jmp 4147,   -- 4146
      .assign "dir" (.var "cur"),   -- 4147
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 4148
      .choose "sk" (.lit 4),   -- 4149
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 4163,   -- 4150
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4151
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4152
      .br (.ne (.var "sn") (.var "ov")) 4157,   -- 4153
      .assign "ov" (.var "sn"),   -- 4154
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4155
      .jmp 4153,   -- 4156
      .br (.eq (.var "ov") (.lit 1)) 4160,   -- 4157
      .prim "vnode_release(dir)",   -- 4158
      .jmp 4160,   -- 4159
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4160
      .jmp 4230,   -- 4161
      .jmp 4163,   -- 4162
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 4168,   -- 4163
      .assign "w" (.var "dir"),   -- 4164
      .assign "r" (.lit 0),   -- 4165
      .jmp 4230,   -- 4166
      .jmp 4168,   -- 4167
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 4192,   -- 4168
      .choose "m" (.lit 3),   -- 4169
      .br (.ne (.var "m") (.sym "NULL" 0)) 4191,   -- 4170
      .choose "x" (.lit 4),   -- 4171
      .br (.ne (.var "x") (.sym "NULL" 0)) 4175,   -- 4172
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4173
      .jmp 4175,   -- 4174
      .assign "c" (.var "x"),   -- 4175
      .br (.ne (.var "c") (.sym "NULL" 0)) 4189,   -- 4176
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4177
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4178
      .br (.ne (.var "sn") (.var "ov")) 4183,   -- 4179
      .assign "ov" (.var "sn"),   -- 4180
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4181
      .jmp 4179,   -- 4182
      .br (.eq (.var "ov") (.lit 1)) 4186,   -- 4183
      .prim "vnode_release(dir)",   -- 4184
      .jmp 4186,   -- 4185
      .assign "dir" (.var "c"),   -- 4186
      .choose "m" (.lit 3),   -- 4187
      .jmp 4190,   -- 4188
      .assign "m" (.sym "NULL" 0),   -- 4189
      .jmp 4170,   -- 4190
      .jmp 4192,   -- 4191
      .choose "w" (.lit 4),   -- 4192
      .br (.ne (.var "w") (.lit 0)) 4197,   -- 4193
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 4194
      .assign "r" (.lit 0),   -- 4195
      .jmp 4198,   -- 4196
      .assign "r" (.lit 1),   -- 4197
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4198
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4199
      .br (.ne (.var "sn") (.var "ov")) 4204,   -- 4200
      .assign "ov" (.var "sn"),   -- 4201
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4202
      .jmp 4200,   -- 4203
      .br (.eq (.var "ov") (.lit 1)) 4207,   -- 4204
      .prim "vnode_release(dir)",   -- 4205
      .jmp 4207,   -- 4206
      .br (.ne (.var "r") (.lit 0)) 4210,   -- 4207
      .jmp 4230,   -- 4208
      .jmp 4210,   -- 4209
      .choose "m" (.lit 3),   -- 4210
      .br (.ne (.var "m") (.sym "NULL" 0)) 4230,   -- 4211
      .choose "x" (.lit 4),   -- 4212
      .br (.ne (.var "x") (.sym "NULL" 0)) 4216,   -- 4213
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4214
      .jmp 4216,   -- 4215
      .assign "c" (.var "x"),   -- 4216
      .br (.ne (.var "c") (.sym "NULL" 0)) 4229,   -- 4217
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4218
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4219
      .br (.ne (.var "sn") (.var "ov")) 4224,   -- 4220
      .assign "ov" (.var "sn"),   -- 4221
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4222
      .jmp 4220,   -- 4223
      .br (.eq (.var "ov") (.lit 1)) 4227,   -- 4224
      .prim "vnode_release(w)",   -- 4225
      .jmp 4227,   -- 4226
      .assign "w" (.var "c"),   -- 4227
      .jmp 4229,   -- 4228
      .jmp 4230,   -- 4229
      .br (.ne (.var "r") (.lit 0)) 4242,   -- 4230
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4231
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4232
      .br (.ne (.var "sn") (.var "ov")) 4237,   -- 4233
      .assign "ov" (.var "sn"),   -- 4234
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4235
      .jmp 4233,   -- 4236
      .br (.eq (.var "ov") (.lit 1)) 4240,   -- 4237
      .prim "vnode_release(cur)",   -- 4238
      .jmp 4240,   -- 4239
      .jmp 4296,   -- 4240
      .jmp 4242,   -- 4241
      .choose "fol" (.lit 2),   -- 4242
      .br (.ne (.var "fol") (.lit 0)) 4285,   -- 4243
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 4244
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 4267,   -- 4245
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4246
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4247
      .br (.ne (.var "sn") (.var "ov")) 4252,   -- 4248
      .assign "ov" (.var "sn"),   -- 4249
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4250
      .jmp 4248,   -- 4251
      .br (.eq (.var "ov") (.lit 1)) 4255,   -- 4252
      .prim "vnode_release(w)",   -- 4253
      .jmp 4255,   -- 4254
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4255
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4256
      .br (.ne (.var "sn") (.var "ov")) 4261,   -- 4257
      .assign "ov" (.var "sn"),   -- 4258
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4259
      .jmp 4257,   -- 4260
      .br (.eq (.var "ov") (.lit 1)) 4264,   -- 4261
      .prim "vnode_release(cur)",   -- 4262
      .jmp 4264,   -- 4263
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 4264
      .jmp 4296,   -- 4265
      .jmp 4267,   -- 4266
      .br (.lt (.lit 3) (.var "w")) 4269,   -- 4267
      .jmp 4267,   -- 4268
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 4269
      .choose "wk" (.lit 2),   -- 4270
      .br (.ne (.var "wk") (.lit 0)) 4284,   -- 4271
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4272
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4273
      .br (.ne (.var "sn") (.var "ov")) 4278,   -- 4274
      .assign "ov" (.var "sn"),   -- 4275
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4276
      .jmp 4274,   -- 4277
      .br (.eq (.var "ov") (.lit 1)) 4281,   -- 4278
      .prim "vnode_release(cur)",   -- 4279
      .jmp 4281,   -- 4280
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4281
      .assign "cur" (.var "root"),   -- 4282
      .jmp 4284,   -- 4283
      .jmp 4295,   -- 4284
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4285
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4286
      .br (.ne (.var "sn") (.var "ov")) 4291,   -- 4287
      .assign "ov" (.var "sn"),   -- 4288
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4289
      .jmp 4287,   -- 4290
      .br (.eq (.var "ov") (.lit 1)) 4294,   -- 4291
      .prim "vnode_release(cur)",   -- 4292
      .jmp 4294,   -- 4293
      .assign "cur" (.var "w"),   -- 4294
      .jmp 4082,   -- 4295
      .br .tt 4317,   -- 4296
      .choose "lnk" (.lit 4),   -- 4297
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4298
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 4303,   -- 4299
      .choose "lnk" (.lit 4),   -- 4300
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4301
      .jmp 4299,   -- 4302
      .assign "stk" (.var "sq"),   -- 4303
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 4307,   -- 4304
      .jmp 4317,   -- 4305
      .jmp 4307,   -- 4306
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 4307
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4308
      .br (.ne (.var "sn") (.var "ov")) 4313,   -- 4309
      .assign "ov" (.var "sn"),   -- 4310
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4311
      .jmp 4309,   -- 4312
      .br (.eq (.var "ov") (.lit 1)) 4316,   -- 4313
      .prim "vnode_release(lnk)",   -- 4314
      .jmp 4316,   -- 4315
      .jmp 4296,   -- 4316
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 4317
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4318
      .br (.ne (.var "sn") (.var "ov")) 4323,   -- 4319
      .assign "ov" (.var "sn"),   -- 4320
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4321
      .jmp 4319,   -- 4322
      .br (.eq (.var "ov") (.lit 1)) 4326,   -- 4323
      .prim "vnode_release(root)",   -- 4324
      .jmp 4326,   -- 4325
      .jmp 4328,   -- 4326
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 4327
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 4328
      .assign "t_" (.lit 0),   -- 4329
      .br (.eq (.var "r") (.lit 0)) 4333,   -- 4330
      .assign "hv" (.var "w"),   -- 4331
      .jmp 4333,   -- 4332
      .assign "h_" (.lit 0),   -- 4333
      .assign "h_" (.lit 0),   -- 4334
      .assign "h_" (.lit 0),   -- 4335
      .jmp 4414,   -- 4336
      .assign "op" (.lit 7),   -- 4337
      .br (.eq (.var "hf") (.lit 0)) 4349,   -- 4338
      .choose "mf" (.lit 3),   -- 4339
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 4340
      .load "e" (Ref.at "fext" (.var "mf")),   -- 4341
      .br (.ne (.var "e") (.lit 0)) 4348,   -- 4342
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 4343
      .br (.eq (.var "ok") (.var "e")) 4347,   -- 4344
      .assign "hf" (.var "mf"),   -- 4345
      .jmp 4347,   -- 4346
      .jmp 4348,   -- 4347
      .jmp 4349,   -- 4348
      .assign "h_" (.lit 0),   -- 4349
      .assign "h_" (.lit 0),   -- 4350
      .assign "h_" (.lit 0),   -- 4351
      .assign "op" (.lit 6),   -- 4352
      .br (.ne (.var "hf") (.lit 0)) 4358,   -- 4353
      .assign "f" (.var "hf"),   -- 4354
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 4355
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 4356
      .jmp 4358,   -- 4357
      .assign "h_" (.lit 0),   -- 4358
      .assign "h_" (.lit 0),   -- 4359
      .assign "h_" (.lit 0),   -- 4360
      .assign "cf" (.var "hf"),   -- 4361
      .br (.eq (.var "cf") (.sym "NULL" 0)) 4365,   -- 4362
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 4363
      .jmp 4414,   -- 4364
      .assign "op" (.lit 9),   -- 4365
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 4374,   -- 4366
      .assign "f" (.var "hf"),   -- 4367
      .load "x" (Ref.at "fv" (.var "f")),   -- 4368
      .br (.ne (.var "x") (.sym "NULL" 0)) 4372,   -- 4369
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4370
      .jmp 4372,   -- 4371
      .assign "hv" (.var "x"),   -- 4372
      .jmp 4374,   -- 4373
      .assign "h_" (.lit 0),   -- 4374
      .assign "h_" (.lit 0),   -- 4375
      .assign "h_" (.lit 0),   -- 4376
      .assign "cv" (.var "hv"),   -- 4377
      .br (.eq (.var "cv") (.sym "NULL" 0)) 4381,   -- 4378
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 4379
      .jmp 4383,   -- 4380
      .assign "cr" (.lit 0),   -- 4381
      .assign "g_" (.lit 0),   -- 4382
      .assign "op" (.lit 8),   -- 4383
      .br (.ne (.var "hf") (.lit 0)) 4411,   -- 4384
      .assign "f" (.var "hf"),   -- 4385
      .assign "hf" (.lit 0),   -- 4386
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 4387
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4388
      .br (.ne (.var "sn") (.var "ov")) 4393,   -- 4389
      .assign "ov" (.var "sn"),   -- 4390
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4391
      .jmp 4389,   -- 4392
      .br (.ne (.var "ov") (.lit 1)) 4396,   -- 4393
      .jmp 4410,   -- 4394
      .jmp 4396,   -- 4395
      .prim "file_release(f)",   -- 4396
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 4397
      .br (.ne (.var "x") (.sym "NULL" 0)) 4409,   -- 4398
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 4399
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4400
      .br (.ne (.var "sn") (.var "ov")) 4405,   -- 4401
      .assign "ov" (.var "sn"),   -- 4402
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4403
      .jmp 4401,   -- 4404
      .br (.eq (.var "ov") (.lit 1)) 4408,   -- 4405
      .prim "vnode_release(x)",   -- 4406
      .jmp 4408,   -- 4407
      .jmp 4409,   -- 4408
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 4409
      .jmp 4411,   -- 4410
      .assign "h_" (.lit 0),   -- 4411
      .assign "h_" (.lit 0),   -- 4412
      .assign "h_" (.lit 0),   -- 4413
      .jmp 5134,   -- 4414
      .choose "b" (.lit 2),   -- 4415
      .br (.ne (.var "b") (.lit 0)) 4718,   -- 4416
      .assign "op" (.lit 13),   -- 4417
      .assign "ls" (.var "hv"),   -- 4418
      .assign "lk" (.lit 0),   -- 4419
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 4435,   -- 4420
      .choose "root" (.lit 4),   -- 4421
      .br (.ne (.var "root") (.lit 0)) 4425,   -- 4422
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4423
      .jmp 4425,   -- 4424
      .br (.ne (.var "root") (.sym "NULL" 0)) 4434,   -- 4425
      .br (.ne (.var "ls") (.sym "NULL" 0)) 4430,   -- 4426
      .assign "start" (.var "ls"),   -- 4427
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4428
      .jmp 4433,   -- 4429
      .choose "start" (.lit 3),   -- 4430
      .assign "start" (.add (.var "start") (.lit 1)),   -- 4431
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4432
      .jmp 4434,   -- 4433
      .jmp 4445,   -- 4434
      .choose "m" (.lit 3),   -- 4435
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4436
      .br (.ne (.var "x") (.sym "NULL" 0)) 4440,   -- 4437
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4438
      .jmp 4440,   -- 4439
      .assign "root" (.var "x"),   -- 4440
      .br (.ne (.var "root") (.sym "NULL" 0)) 4445,   -- 4441
      .assign "start" (.var "root"),   -- 4442
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4443
      .jmp 4445,   -- 4444
      .br (.ne (.var "root") (.sym "NULL" 0)) 4708,   -- 4445
      .assign "stk" (.lit 0),   -- 4446
      .assign "cur" (.var "start"),   -- 4447
      .assign "nl" (.lit 0),   -- 4448
      .choose "wk" (.lit 2),   -- 4449
      .br (.ne (.var "wk") (.lit 0)) 4463,   -- 4450
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4451
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4452
      .br (.ne (.var "sn") (.var "ov")) 4457,   -- 4453
      .assign "ov" (.var "sn"),   -- 4454
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4455
      .jmp 4453,   -- 4456
      .br (.eq (.var "ov") (.lit 1)) 4460,   -- 4457
      .prim "vnode_release(cur)",   -- 4458
      .jmp 4460,   -- 4459
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4460
      .assign "cur" (.var "root"),   -- 4461
      .jmp 4463,   -- 4462
      .br .tt 4677,   -- 4463
      .choose "wk" (.lit 5),   -- 4464
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 4502,   -- 4465
      .choose "lnk" (.lit 4),   -- 4466
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4467
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 4472,   -- 4468
      .choose "lnk" (.lit 4),   -- 4469
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4470
      .jmp 4468,   -- 4471
      .assign "stk" (.var "sq"),   -- 4472
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 4492,   -- 4473
      .choose "nd" (.lit 2),   -- 4474
      .br (.ne (.var "nd") (.lit 0)) 4488,   -- 4475
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4476
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4477
      .br (.ne (.var "sn") (.var "ov")) 4482,   -- 4478
      .assign "ov" (.var "sn"),   -- 4479
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4480
      .jmp 4478,   -- 4481
      .br (.eq (.var "ov") (.lit 1)) 4485,   -- 4482
      .prim "vnode_release(cur)",   -- 4483
      .jmp 4485,   -- 4484
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4485
      .jmp 4677,   -- 4486
      .jmp 4491,   -- 4487
      .assign "w" (.var "cur"),   -- 4488
      .assign "r" (.lit 0),   -- 4489
      .jmp 4677,   -- 4490
      .jmp 4501,   -- 4491
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 4492
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4493
      .br (.ne (.var "sn") (.var "ov")) 4498,   -- 4494
      .assign "ov" (.var "sn"),   -- 4495
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4496
      .jmp 4494,   -- 4497
      .br (.eq (.var "ov") (.lit 1)) 4501,   -- 4498
      .prim "vnode_release(lnk)",   -- 4499
      .jmp 4501,   -- 4500
      .jmp 4676,   -- 4501
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 4515,   -- 4502
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4503
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4504
      .br (.ne (.var "sn") (.var "ov")) 4509,   -- 4505
      .assign "ov" (.var "sn"),   -- 4506
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4507
      .jmp 4505,   -- 4508
      .br (.eq (.var "ov") (.lit 1)) 4512,   -- 4509
      .prim "vnode_release(cur)",   -- 4510
      .jmp 4512,   -- 4511
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 4512
      .jmp 4677,   -- 4513
      .jmp 4515,   -- 4514
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 4528,   -- 4515
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4516
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4517
      .br (.ne (.var "sn") (.var "ov")) 4522,   -- 4518
      .assign "ov" (.var "sn"),   -- 4519
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4520
      .jmp 4518,   -- 4521
      .br (.eq (.var "ov") (.lit 1)) 4525,   -- 4522
      .prim "vnode_release(cur)",   -- 4523
      .jmp 4525,   -- 4524
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4525
      .jmp 4677,   -- 4526
      .jmp 4528,   -- 4527
      .assign "dir" (.var "cur"),   -- 4528
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 4529
      .choose "sk" (.lit 4),   -- 4530
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 4544,   -- 4531
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4532
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4533
      .br (.ne (.var "sn") (.var "ov")) 4538,   -- 4534
      .assign "ov" (.var "sn"),   -- 4535
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4536
      .jmp 4534,   -- 4537
      .br (.eq (.var "ov") (.lit 1)) 4541,   -- 4538
      .prim "vnode_release(dir)",   -- 4539
      .jmp 4541,   -- 4540
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4541
      .jmp 4611,   -- 4542
      .jmp 4544,   -- 4543
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 4549,   -- 4544
      .assign "w" (.var "dir"),   -- 4545
      .assign "r" (.lit 0),   -- 4546
      .jmp 4611,   -- 4547
      .jmp 4549,   -- 4548
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 4573,   -- 4549
      .choose "m" (.lit 3),   -- 4550
      .br (.ne (.var "m") (.sym "NULL" 0)) 4572,   -- 4551
      .choose "x" (.lit 4),   -- 4552
      .br (.ne (.var "x") (.sym "NULL" 0)) 4556,   -- 4553
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4554
      .jmp 4556,   -- 4555
      .assign "c" (.var "x"),   -- 4556
      .br (.ne (.var "c") (.sym "NULL" 0)) 4570,   -- 4557
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4558
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4559
      .br (.ne (.var "sn") (.var "ov")) 4564,   -- 4560
      .assign "ov" (.var "sn"),   -- 4561
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4562
      .jmp 4560,   -- 4563
      .br (.eq (.var "ov") (.lit 1)) 4567,   -- 4564
      .prim "vnode_release(dir)",   -- 4565
      .jmp 4567,   -- 4566
      .assign "dir" (.var "c"),   -- 4567
      .choose "m" (.lit 3),   -- 4568
      .jmp 4571,   -- 4569
      .assign "m" (.sym "NULL" 0),   -- 4570
      .jmp 4551,   -- 4571
      .jmp 4573,   -- 4572
      .choose "w" (.lit 4),   -- 4573
      .br (.ne (.var "w") (.lit 0)) 4578,   -- 4574
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 4575
      .assign "r" (.lit 0),   -- 4576
      .jmp 4579,   -- 4577
      .assign "r" (.lit 1),   -- 4578
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4579
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4580
      .br (.ne (.var "sn") (.var "ov")) 4585,   -- 4581
      .assign "ov" (.var "sn"),   -- 4582
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4583
      .jmp 4581,   -- 4584
      .br (.eq (.var "ov") (.lit 1)) 4588,   -- 4585
      .prim "vnode_release(dir)",   -- 4586
      .jmp 4588,   -- 4587
      .br (.ne (.var "r") (.lit 0)) 4591,   -- 4588
      .jmp 4611,   -- 4589
      .jmp 4591,   -- 4590
      .choose "m" (.lit 3),   -- 4591
      .br (.ne (.var "m") (.sym "NULL" 0)) 4611,   -- 4592
      .choose "x" (.lit 4),   -- 4593
      .br (.ne (.var "x") (.sym "NULL" 0)) 4597,   -- 4594
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4595
      .jmp 4597,   -- 4596
      .assign "c" (.var "x"),   -- 4597
      .br (.ne (.var "c") (.sym "NULL" 0)) 4610,   -- 4598
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4599
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4600
      .br (.ne (.var "sn") (.var "ov")) 4605,   -- 4601
      .assign "ov" (.var "sn"),   -- 4602
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4603
      .jmp 4601,   -- 4604
      .br (.eq (.var "ov") (.lit 1)) 4608,   -- 4605
      .prim "vnode_release(w)",   -- 4606
      .jmp 4608,   -- 4607
      .assign "w" (.var "c"),   -- 4608
      .jmp 4610,   -- 4609
      .jmp 4611,   -- 4610
      .br (.ne (.var "r") (.lit 0)) 4623,   -- 4611
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4612
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4613
      .br (.ne (.var "sn") (.var "ov")) 4618,   -- 4614
      .assign "ov" (.var "sn"),   -- 4615
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4616
      .jmp 4614,   -- 4617
      .br (.eq (.var "ov") (.lit 1)) 4621,   -- 4618
      .prim "vnode_release(cur)",   -- 4619
      .jmp 4621,   -- 4620
      .jmp 4677,   -- 4621
      .jmp 4623,   -- 4622
      .choose "fol" (.lit 2),   -- 4623
      .br (.ne (.var "fol") (.lit 0)) 4666,   -- 4624
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 4625
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 4648,   -- 4626
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4627
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4628
      .br (.ne (.var "sn") (.var "ov")) 4633,   -- 4629
      .assign "ov" (.var "sn"),   -- 4630
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4631
      .jmp 4629,   -- 4632
      .br (.eq (.var "ov") (.lit 1)) 4636,   -- 4633
      .prim "vnode_release(w)",   -- 4634
      .jmp 4636,   -- 4635
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4636
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4637
      .br (.ne (.var "sn") (.var "ov")) 4642,   -- 4638
      .assign "ov" (.var "sn"),   -- 4639
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4640
      .jmp 4638,   -- 4641
      .br (.eq (.var "ov") (.lit 1)) 4645,   -- 4642
      .prim "vnode_release(cur)",   -- 4643
      .jmp 4645,   -- 4644
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 4645
      .jmp 4677,   -- 4646
      .jmp 4648,   -- 4647
      .br (.lt (.lit 3) (.var "w")) 4650,   -- 4648
      .jmp 4648,   -- 4649
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 4650
      .choose "wk" (.lit 2),   -- 4651
      .br (.ne (.var "wk") (.lit 0)) 4665,   -- 4652
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4653
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4654
      .br (.ne (.var "sn") (.var "ov")) 4659,   -- 4655
      .assign "ov" (.var "sn"),   -- 4656
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4657
      .jmp 4655,   -- 4658
      .br (.eq (.var "ov") (.lit 1)) 4662,   -- 4659
      .prim "vnode_release(cur)",   -- 4660
      .jmp 4662,   -- 4661
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4662
      .assign "cur" (.var "root"),   -- 4663
      .jmp 4665,   -- 4664
      .jmp 4676,   -- 4665
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4666
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4667
      .br (.ne (.var "sn") (.var "ov")) 4672,   -- 4668
      .assign "ov" (.var "sn"),   -- 4669
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4670
      .jmp 4668,   -- 4671
      .br (.eq (.var "ov") (.lit 1)) 4675,   -- 4672
      .prim "vnode_release(cur)",   -- 4673
      .jmp 4675,   -- 4674
      .assign "cur" (.var "w"),   -- 4675
      .jmp 4463,   -- 4676
      .br .tt 4698,   -- 4677
      .choose "lnk" (.lit 4),   -- 4678
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4679
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 4684,   -- 4680
      .choose "lnk" (.lit 4),   -- 4681
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4682
      .jmp 4680,   -- 4683
      .assign "stk" (.var "sq"),   -- 4684
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 4688,   -- 4685
      .jmp 4698,   -- 4686
      .jmp 4688,   -- 4687
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 4688
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4689
      .br (.ne (.var "sn") (.var "ov")) 4694,   -- 4690
      .assign "ov" (.var "sn"),   -- 4691
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4692
      .jmp 4690,   -- 4693
      .br (.eq (.var "ov") (.lit 1)) 4697,   -- 4694
      .prim "vnode_release(lnk)",   -- 4695
      .jmp 4697,   -- 4696
      .jmp 4677,   -- 4697
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 4698
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4699
      .br (.ne (.var "sn") (.var "ov")) 4704,   -- 4700
      .assign "ov" (.var "sn"),   -- 4701
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4702
      .jmp 4700,   -- 4703
      .br (.eq (.var "ov") (.lit 1)) 4707,   -- 4704
      .prim "vnode_release(root)",   -- 4705
      .jmp 4707,   -- 4706
      .jmp 4709,   -- 4707
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 4708
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 4709
      .assign "t_" (.lit 0),   -- 4710
      .br (.eq (.var "r") (.lit 0)) 4714,   -- 4711
      .assign "hv" (.var "w"),   -- 4712
      .jmp 4714,   -- 4713
      .assign "h_" (.lit 0),   -- 4714
      .assign "h_" (.lit 0),   -- 4715
      .assign "h_" (.lit 0),   -- 4716
      .jmp 5134,   -- 4717
      .assign "g_" (.lit 0),   -- 4718
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 4722,   -- 4719
      .assign "cr" (.lit 0),   -- 4720
      .jmp 4820,   -- 4721
      .assign "op" (.lit 7),   -- 4722
      .br (.eq (.var "hf") (.lit 0)) 4734,   -- 4723
      .choose "mf" (.lit 3),   -- 4724
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 4725
      .load "e" (Ref.at "fext" (.var "mf")),   -- 4726
      .br (.ne (.var "e") (.lit 0)) 4733,   -- 4727
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 4728
      .br (.eq (.var "ok") (.var "e")) 4732,   -- 4729
      .assign "hf" (.var "mf"),   -- 4730
      .jmp 4732,   -- 4731
      .jmp 4733,   -- 4732
      .jmp 4734,   -- 4733
      .assign "h_" (.lit 0),   -- 4734
      .assign "h_" (.lit 0),   -- 4735
      .assign "h_" (.lit 0),   -- 4736
      .assign "op" (.lit 6),   -- 4737
      .br (.ne (.var "hf") (.lit 0)) 4743,   -- 4738
      .assign "f" (.var "hf"),   -- 4739
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 4740
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 4741
      .jmp 4743,   -- 4742
      .assign "h_" (.lit 0),   -- 4743
      .assign "h_" (.lit 0),   -- 4744
      .assign "h_" (.lit 0),   -- 4745
      .assign "cf" (.var "hf"),   -- 4746
      .br (.eq (.var "cf") (.sym "NULL" 0)) 4750,   -- 4747
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 4748
      .jmp 4820,   -- 4749
      .assign "cr" (.lit 0),   -- 4750
      .assign "op" (.lit 9),   -- 4751
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 4760,   -- 4752
      .assign "f" (.var "hf"),   -- 4753
      .load "x" (Ref.at "fv" (.var "f")),   -- 4754
      .br (.ne (.var "x") (.sym "NULL" 0)) 4758,   -- 4755
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4756
      .jmp 4758,   -- 4757
      .assign "hv" (.var "x"),   -- 4758
      .jmp 4760,   -- 4759
      .assign "h_" (.lit 0),   -- 4760
      .assign "h_" (.lit 0),   -- 4761
      .assign "h_" (.lit 0),   -- 4762
      .assign "cv" (.var "hv"),   -- 4763
      .br (.eq (.var "cv") (.sym "NULL" 0)) 4767,   -- 4764
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 4765
      .jmp 4789,   -- 4766
      .choose "d" (.lit 2),   -- 4767
      .br (.eq (.var "d") (.lit 0)) 4788,   -- 4768
      .assign "op" (.lit 3),   -- 4769
      .br (.ne (.var "hv") (.lit 0)) 4783,   -- 4770
      .assign "v" (.var "hv"),   -- 4771
      .assign "hv" (.lit 0),   -- 4772
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 4773
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4774
      .br (.ne (.var "sn") (.var "ov")) 4779,   -- 4775
      .assign "ov" (.var "sn"),   -- 4776
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4777
      .jmp 4775,   -- 4778
      .br (.eq (.var "ov") (.lit 1)) 4782,   -- 4779
      .prim "vnode_release(v)",   -- 4780
      .jmp 4782,   -- 4781
      .jmp 4783,   -- 4782
      .assign "h_" (.lit 0),   -- 4783
      .assign "h_" (.lit 0),   -- 4784
      .assign "h_" (.lit 0),   -- 4785
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 4786
      .jmp 4789,   -- 4787
      .assign "g_" (.lit 0),   -- 4788
      .assign "op" (.lit 8),   -- 4789
      .br (.ne (.var "hf") (.lit 0)) 4817,   -- 4790
      .assign "f" (.var "hf"),   -- 4791
      .assign "hf" (.lit 0),   -- 4792
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 4793
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4794
      .br (.ne (.var "sn") (.var "ov")) 4799,   -- 4795
      .assign "ov" (.var "sn"),   -- 4796
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4797
      .jmp 4795,   -- 4798
      .br (.ne (.var "ov") (.lit 1)) 4802,   -- 4799
      .jmp 4816,   -- 4800
      .jmp 4802,   -- 4801
      .prim "file_release(f)",   -- 4802
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 4803
      .br (.ne (.var "x") (.sym "NULL" 0)) 4815,   -- 4804
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 4805
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4806
      .br (.ne (.var "sn") (.var "ov")) 4811,   -- 4807
      .assign "ov" (.var "sn"),   -- 4808
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4809
      .jmp 4807,   -- 4810
      .br (.eq (.var "ov") (.lit 1)) 4814,   -- 4811
      .prim "vnode_release(x)",   -- 4812
      .jmp 4814,   -- 4813
      .jmp 4815,   -- 4814
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 4815
      .jmp 4817,   -- 4816
      .assign "h_" (.lit 0),   -- 4817
      .assign "h_" (.lit 0),   -- 4818
      .assign "h_" (.lit 0),   -- 4819
      .br (.eq (.var "cr") (.lit 0)) 5134,   -- 4820
      .assign "op" (.lit 13),   -- 4821
      .assign "ls" (.var "hv"),   -- 4822
      .assign "lk" (.lit 0),   -- 4823
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 4839,   -- 4824
      .choose "root" (.lit 4),   -- 4825
      .br (.ne (.var "root") (.lit 0)) 4829,   -- 4826
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4827
      .jmp 4829,   -- 4828
      .br (.ne (.var "root") (.sym "NULL" 0)) 4838,   -- 4829
      .br (.ne (.var "ls") (.sym "NULL" 0)) 4834,   -- 4830
      .assign "start" (.var "ls"),   -- 4831
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4832
      .jmp 4837,   -- 4833
      .choose "start" (.lit 3),   -- 4834
      .assign "start" (.add (.var "start") (.lit 1)),   -- 4835
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4836
      .jmp 4838,   -- 4837
      .jmp 4849,   -- 4838
      .choose "m" (.lit 3),   -- 4839
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4840
      .br (.ne (.var "x") (.sym "NULL" 0)) 4844,   -- 4841
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4842
      .jmp 4844,   -- 4843
      .assign "root" (.var "x"),   -- 4844
      .br (.ne (.var "root") (.sym "NULL" 0)) 4849,   -- 4845
      .assign "start" (.var "root"),   -- 4846
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4847
      .jmp 4849,   -- 4848
      .br (.ne (.var "root") (.sym "NULL" 0)) 5112,   -- 4849
      .assign "stk" (.lit 0),   -- 4850
      .assign "cur" (.var "start"),   -- 4851
      .assign "nl" (.lit 0),   -- 4852
      .choose "wk" (.lit 2),   -- 4853
      .br (.ne (.var "wk") (.lit 0)) 4867,   -- 4854
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4855
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4856
      .br (.ne (.var "sn") (.var "ov")) 4861,   -- 4857
      .assign "ov" (.var "sn"),   -- 4858
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4859
      .jmp 4857,   -- 4860
      .br (.eq (.var "ov") (.lit 1)) 4864,   -- 4861
      .prim "vnode_release(cur)",   -- 4862
      .jmp 4864,   -- 4863
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4864
      .assign "cur" (.var "root"),   -- 4865
      .jmp 4867,   -- 4866
      .br .tt 5081,   -- 4867
      .choose "wk" (.lit 5),   -- 4868
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 4906,   -- 4869
      .choose "lnk" (.lit 4),   -- 4870
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4871
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 4876,   -- 4872
      .choose "lnk" (.lit 4),   -- 4873
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4874
      .jmp 4872,   -- 4875
      .assign "stk" (.var "sq"),   -- 4876
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 4896,   -- 4877
      .choose "nd" (.lit 2),   -- 4878
      .br (.ne (.var "nd") (.lit 0)) 4892,   -- 4879
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4880
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4881
      .br (.ne (.var "sn") (.var "ov")) 4886,   -- 4882
      .assign "ov" (.var "sn"),   -- 4883
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4884
      .jmp 4882,   -- 4885
      .br (.eq (.var "ov") (.lit 1)) 4889,   -- 4886
      .prim "vnode_release(cur)",   -- 4887
      .jmp 4889,   -- 4888
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4889
      .jmp 5081,   -- 4890
      .jmp 4895,   -- 4891
      .assign "w" (.var "cur"),   -- 4892
      .assign "r" (.lit 0),   -- 4893
      .jmp 5081,   -- 4894
      .jmp 4905,   -- 4895
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 4896
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4897
      .br (.ne (.var "sn") (.var "ov")) 4902,   -- 4898
      .assign "ov" (.var "sn"),   -- 4899
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4900
      .jmp 4898,   -- 4901
      .br (.eq (.var "ov") (.lit 1)) 4905,   -- 4902
      .prim "vnode_release(lnk)",   -- 4903
      .jmp 4905,   -- 4904
      .jmp 5080,   -- 4905
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 4919,   -- 4906
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4907
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4908
      .br (.ne (.var "sn") (.var "ov")) 4913,   -- 4909
      .assign "ov" (.var "sn"),   -- 4910
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4911
      .jmp 4909,   -- 4912
      .br (.eq (.var "ov") (.lit 1)) 4916,   -- 4913
      .prim "vnode_release(cur)",   -- 4914
      .jmp 4916,   -- 4915
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 4916
      .jmp 5081,   -- 4917
      .jmp 4919,   -- 4918
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 4932,   -- 4919
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4920
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4921
      .br (.ne (.var "sn") (.var "ov")) 4926,   -- 4922
      .assign "ov" (.var "sn"),   -- 4923
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4924
      .jmp 4922,   -- 4925
      .br (.eq (.var "ov") (.lit 1)) 4929,   -- 4926
      .prim "vnode_release(cur)",   -- 4927
      .jmp 4929,   -- 4928
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4929
      .jmp 5081,   -- 4930
      .jmp 4932,   -- 4931
      .assign "dir" (.var "cur"),   -- 4932
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 4933
      .choose "sk" (.lit 4),   -- 4934
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 4948,   -- 4935
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4936
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4937
      .br (.ne (.var "sn") (.var "ov")) 4942,   -- 4938
      .assign "ov" (.var "sn"),   -- 4939
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4940
      .jmp 4938,   -- 4941
      .br (.eq (.var "ov") (.lit 1)) 4945,   -- 4942
      .prim "vnode_release(dir)",   -- 4943
      .jmp 4945,   -- 4944
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4945
      .jmp 5015,   -- 4946
      .jmp 4948,   -- 4947
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 4953,   -- 4948
      .assign "w" (.var "dir"),   -- 4949
      .assign "r" (.lit 0),   -- 4950
      .jmp 5015,   -- 4951
      .jmp 4953,   -- 4952
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 4977,   -- 4953
      .choose "m" (.lit 3),   -- 4954
      .br (.ne (.var "m") (.sym "NULL" 0)) 4976,   -- 4955
      .choose "x" (.lit 4),   -- 4956
      .br (.ne (.var "x") (.sym "NULL" 0)) 4960,   -- 4957
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4958
      .jmp 4960,   -- 4959
      .assign "c" (.var "x"),   -- 4960
      .br (.ne (.var "c") (.sym "NULL" 0)) 4974,   -- 4961
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4962
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4963
      .br (.ne (.var "sn") (.var "ov")) 4968,   -- 4964
      .assign "ov" (.var "sn"),   -- 4965
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4966
      .jmp 4964,   -- 4967
      .br (.eq (.var "ov") (.lit 1)) 4971,   -- 4968
      .prim "vnode_release(dir)",   -- 4969
      .jmp 4971,   -- 4970
      .assign "dir" (.var "c"),   -- 4971
      .choose "m" (.lit 3),   -- 4972
      .jmp 4975,   -- 4973
      .assign "m" (.sym "NULL" 0),   -- 4974
      .jmp 4955,   -- 4975
      .jmp 4977,   -- 4976
      .choose "w" (.lit 4),   -- 4977
      .br (.ne (.var "w") (.lit 0)) 4982,   -- 4978
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 4979
      .assign "r" (.lit 0),   -- 4980
      .jmp 4983,   -- 4981
      .assign "r" (.lit 1),   -- 4982
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4983
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4984
      .br (.ne (.var "sn") (.var "ov")) 4989,   -- 4985
      .assign "ov" (.var "sn"),   -- 4986
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4987
      .jmp 4985,   -- 4988
      .br (.eq (.var "ov") (.lit 1)) 4992,   -- 4989
      .prim "vnode_release(dir)",   -- 4990
      .jmp 4992,   -- 4991
      .br (.ne (.var "r") (.lit 0)) 4995,   -- 4992
      .jmp 5015,   -- 4993
      .jmp 4995,   -- 4994
      .choose "m" (.lit 3),   -- 4995
      .br (.ne (.var "m") (.sym "NULL" 0)) 5015,   -- 4996
      .choose "x" (.lit 4),   -- 4997
      .br (.ne (.var "x") (.sym "NULL" 0)) 5001,   -- 4998
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4999
      .jmp 5001,   -- 5000
      .assign "c" (.var "x"),   -- 5001
      .br (.ne (.var "c") (.sym "NULL" 0)) 5014,   -- 5002
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 5003
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5004
      .br (.ne (.var "sn") (.var "ov")) 5009,   -- 5005
      .assign "ov" (.var "sn"),   -- 5006
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5007
      .jmp 5005,   -- 5008
      .br (.eq (.var "ov") (.lit 1)) 5012,   -- 5009
      .prim "vnode_release(w)",   -- 5010
      .jmp 5012,   -- 5011
      .assign "w" (.var "c"),   -- 5012
      .jmp 5014,   -- 5013
      .jmp 5015,   -- 5014
      .br (.ne (.var "r") (.lit 0)) 5027,   -- 5015
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5016
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5017
      .br (.ne (.var "sn") (.var "ov")) 5022,   -- 5018
      .assign "ov" (.var "sn"),   -- 5019
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5020
      .jmp 5018,   -- 5021
      .br (.eq (.var "ov") (.lit 1)) 5025,   -- 5022
      .prim "vnode_release(cur)",   -- 5023
      .jmp 5025,   -- 5024
      .jmp 5081,   -- 5025
      .jmp 5027,   -- 5026
      .choose "fol" (.lit 2),   -- 5027
      .br (.ne (.var "fol") (.lit 0)) 5070,   -- 5028
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 5029
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 5052,   -- 5030
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 5031
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5032
      .br (.ne (.var "sn") (.var "ov")) 5037,   -- 5033
      .assign "ov" (.var "sn"),   -- 5034
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5035
      .jmp 5033,   -- 5036
      .br (.eq (.var "ov") (.lit 1)) 5040,   -- 5037
      .prim "vnode_release(w)",   -- 5038
      .jmp 5040,   -- 5039
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5040
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5041
      .br (.ne (.var "sn") (.var "ov")) 5046,   -- 5042
      .assign "ov" (.var "sn"),   -- 5043
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5044
      .jmp 5042,   -- 5045
      .br (.eq (.var "ov") (.lit 1)) 5049,   -- 5046
      .prim "vnode_release(cur)",   -- 5047
      .jmp 5049,   -- 5048
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 5049
      .jmp 5081,   -- 5050
      .jmp 5052,   -- 5051
      .br (.lt (.lit 3) (.var "w")) 5054,   -- 5052
      .jmp 5052,   -- 5053
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 5054
      .choose "wk" (.lit 2),   -- 5055
      .br (.ne (.var "wk") (.lit 0)) 5069,   -- 5056
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5057
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5058
      .br (.ne (.var "sn") (.var "ov")) 5063,   -- 5059
      .assign "ov" (.var "sn"),   -- 5060
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5061
      .jmp 5059,   -- 5062
      .br (.eq (.var "ov") (.lit 1)) 5066,   -- 5063
      .prim "vnode_release(cur)",   -- 5064
      .jmp 5066,   -- 5065
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 5066
      .assign "cur" (.var "root"),   -- 5067
      .jmp 5069,   -- 5068
      .jmp 5080,   -- 5069
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5070
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5071
      .br (.ne (.var "sn") (.var "ov")) 5076,   -- 5072
      .assign "ov" (.var "sn"),   -- 5073
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5074
      .jmp 5072,   -- 5075
      .br (.eq (.var "ov") (.lit 1)) 5079,   -- 5076
      .prim "vnode_release(cur)",   -- 5077
      .jmp 5079,   -- 5078
      .assign "cur" (.var "w"),   -- 5079
      .jmp 4867,   -- 5080
      .br .tt 5102,   -- 5081
      .choose "lnk" (.lit 4),   -- 5082
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 5083
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 5088,   -- 5084
      .choose "lnk" (.lit 4),   -- 5085
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 5086
      .jmp 5084,   -- 5087
      .assign "stk" (.var "sq"),   -- 5088
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 5092,   -- 5089
      .jmp 5102,   -- 5090
      .jmp 5092,   -- 5091
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 5092
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5093
      .br (.ne (.var "sn") (.var "ov")) 5098,   -- 5094
      .assign "ov" (.var "sn"),   -- 5095
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5096
      .jmp 5094,   -- 5097
      .br (.eq (.var "ov") (.lit 1)) 5101,   -- 5098
      .prim "vnode_release(lnk)",   -- 5099
      .jmp 5101,   -- 5100
      .jmp 5081,   -- 5101
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 5102
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5103
      .br (.ne (.var "sn") (.var "ov")) 5108,   -- 5104
      .assign "ov" (.var "sn"),   -- 5105
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5106
      .jmp 5104,   -- 5107
      .br (.eq (.var "ov") (.lit 1)) 5111,   -- 5108
      .prim "vnode_release(root)",   -- 5109
      .jmp 5111,   -- 5110
      .jmp 5113,   -- 5111
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 5112
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 5113
      .br (.ne (.var "ls") (.sym "NULL" 0)) 5127,   -- 5114
      .assign "v" (.var "hv"),   -- 5115
      .assign "hv" (.lit 0),   -- 5116
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5117
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5118
      .br (.ne (.var "sn") (.var "ov")) 5123,   -- 5119
      .assign "ov" (.var "sn"),   -- 5120
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5121
      .jmp 5119,   -- 5122
      .br (.eq (.var "ov") (.lit 1)) 5126,   -- 5123
      .prim "vnode_release(v)",   -- 5124
      .jmp 5126,   -- 5125
      .jmp 5127,   -- 5126
      .br (.eq (.var "r") (.lit 0)) 5130,   -- 5127
      .assign "hv" (.var "w"),   -- 5128
      .jmp 5130,   -- 5129
      .assign "h_" (.lit 0),   -- 5130
      .assign "h_" (.lit 0),   -- 5131
      .assign "h_" (.lit 0),   -- 5132
      .jmp 5134,   -- 5133
      .assign "cv" (.var "hv"),   -- 5134
      .br (.ne (.var "cv") (.sym "NULL" 0)) 5370,   -- 5135
      .choose "cok" (.lit 2),   -- 5136
      .br (.ne (.var "cok") (.lit 0)) 5157,   -- 5137
      .assign "op" (.lit 3),   -- 5138
      .br (.ne (.var "hv") (.lit 0)) 5152,   -- 5139
      .assign "v" (.var "hv"),   -- 5140
      .assign "hv" (.lit 0),   -- 5141
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5142
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5143
      .br (.ne (.var "sn") (.var "ov")) 5148,   -- 5144
      .assign "ov" (.var "sn"),   -- 5145
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5146
      .jmp 5144,   -- 5147
      .br (.eq (.var "ov") (.lit 1)) 5151,   -- 5148
      .prim "vnode_release(v)",   -- 5149
      .jmp 5151,   -- 5150
      .jmp 5152,   -- 5151
      .assign "h_" (.lit 0),   -- 5152
      .assign "h_" (.lit 0),   -- 5153
      .assign "h_" (.lit 0),   -- 5154
      .assign "cr" (.sym "ERR(EEXIST)" 18446744073709551599),   -- 5155
      .jmp 5369,   -- 5156
      .choose "cok" (.lit 2),   -- 5157
      .br (.ne (.var "cok") (.lit 0)) 5178,   -- 5158
      .assign "op" (.lit 3),   -- 5159
      .br (.ne (.var "hv") (.lit 0)) 5173,   -- 5160
      .assign "v" (.var "hv"),   -- 5161
      .assign "hv" (.lit 0),   -- 5162
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5163
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5164
      .br (.ne (.var "sn") (.var "ov")) 5169,   -- 5165
      .assign "ov" (.var "sn"),   -- 5166
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5167
      .jmp 5165,   -- 5168
      .br (.eq (.var "ov") (.lit 1)) 5172,   -- 5169
      .prim "vnode_release(v)",   -- 5170
      .jmp 5172,   -- 5171
      .jmp 5173,   -- 5172
      .assign "h_" (.lit 0),   -- 5173
      .assign "h_" (.lit 0),   -- 5174
      .assign "h_" (.lit 0),   -- 5175
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 5176
      .jmp 5369,   -- 5177
      .choose "cok" (.lit 2),   -- 5178
      .br (.ne (.var "cok") (.lit 0)) 5199,   -- 5179
      .assign "op" (.lit 3),   -- 5180
      .br (.ne (.var "hv") (.lit 0)) 5194,   -- 5181
      .assign "v" (.var "hv"),   -- 5182
      .assign "hv" (.lit 0),   -- 5183
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5184
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5185
      .br (.ne (.var "sn") (.var "ov")) 5190,   -- 5186
      .assign "ov" (.var "sn"),   -- 5187
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5188
      .jmp 5186,   -- 5189
      .br (.eq (.var "ov") (.lit 1)) 5193,   -- 5190
      .prim "vnode_release(v)",   -- 5191
      .jmp 5193,   -- 5192
      .jmp 5194,   -- 5193
      .assign "h_" (.lit 0),   -- 5194
      .assign "h_" (.lit 0),   -- 5195
      .assign "h_" (.lit 0),   -- 5196
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 5197
      .jmp 5369,   -- 5198
      .choose "cok" (.lit 2),   -- 5199
      .br (.ne (.var "cok") (.lit 0)) 5220,   -- 5200
      .assign "op" (.lit 3),   -- 5201
      .br (.ne (.var "hv") (.lit 0)) 5215,   -- 5202
      .assign "v" (.var "hv"),   -- 5203
      .assign "hv" (.lit 0),   -- 5204
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5205
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5206
      .br (.ne (.var "sn") (.var "ov")) 5211,   -- 5207
      .assign "ov" (.var "sn"),   -- 5208
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5209
      .jmp 5207,   -- 5210
      .br (.eq (.var "ov") (.lit 1)) 5214,   -- 5211
      .prim "vnode_release(v)",   -- 5212
      .jmp 5214,   -- 5213
      .jmp 5215,   -- 5214
      .assign "h_" (.lit 0),   -- 5215
      .assign "h_" (.lit 0),   -- 5216
      .assign "h_" (.lit 0),   -- 5217
      .assign "cr" (.sym "ERR(EISDIR)" 18446744073709551595),   -- 5218
      .jmp 5369,   -- 5219
      .assign "cf" (.sym "NULL" 0),   -- 5220
      .assign "op" (.lit 4),   -- 5221
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 5268,   -- 5222
      .assign "v" (.var "hv"),   -- 5223
      .choose "nf" (.lit 4),   -- 5224
      .br (.ne (.var "nf") (.lit 0)) 5232,   -- 5225
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 5226
      .br (.eq (.var "ok") (.lit 0)) 5230,   -- 5227
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 5228
      .jmp 5231,   -- 5229
      .assign "nf" (.lit 0),   -- 5230
      .jmp 5232,   -- 5231
      .br (.eq (.var "nf") (.sym "NULL" 0)) 5235,   -- 5232
      .jmp 5264,   -- 5233
      .jmp 5235,   -- 5234
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 5235
      .xchg "_" (Ref.at "fv" (.var "nf")) (.var "v"),   -- 5236
      .choose "r" (.lit 2),   -- 5237
      .br (.ne (.var "r") (.lit 0)) 5264,   -- 5238
      .load "ov" (Ref.at "frefs" (.var "nf")),   -- 5239
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5240
      .br (.ne (.var "sn") (.var "ov")) 5245,   -- 5241
      .assign "ov" (.var "sn"),   -- 5242
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5243
      .jmp 5241,   -- 5244
      .br (.ne (.var "ov") (.lit 1)) 5248,   -- 5245
      .jmp 5262,   -- 5246
      .jmp 5248,   -- 5247
      .prim "file_release(nf)",   -- 5248
      .xchg "x" (Ref.at "fv" (.var "nf")) (.sym "NULL" 0),   -- 5249
      .br (.ne (.var "x") (.sym "NULL" 0)) 5261,   -- 5250
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 5251
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5252
      .br (.ne (.var "sn") (.var "ov")) 5257,   -- 5253
      .assign "ov" (.var "sn"),   -- 5254
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5255
      .jmp 5253,   -- 5256
      .br (.eq (.var "ov") (.lit 1)) 5260,   -- 5257
      .prim "vnode_release(x)",   -- 5258
      .jmp 5260,   -- 5259
      .jmp 5261,   -- 5260
      .xchg "_" (Ref.at "flive" (.var "nf")) (.lit 0),   -- 5261
      .jmp 5264,   -- 5262
      .jmp 5264,   -- 5263
      .br (.and (.ne (.var "nf") (.lit 0)) (.eq (.var "r") (.lit 0))) 5267,   -- 5264
      .assign "hf" (.var "nf"),   -- 5265
      .jmp 5267,   -- 5266
      .jmp 5268,   -- 5267
      .assign "h_" (.lit 0),   -- 5268
      .assign "h_" (.lit 0),   -- 5269
      .assign "h_" (.lit 0),   -- 5270
      .assign "cf" (.var "hf"),   -- 5271
      .assign "cr" (.mul (.sym "ERR(ENFILE)" 18446744073709551593) (.sub (.lit 1) (.var "hf"))),   -- 5272
      .assign "op" (.lit 3),   -- 5273
      .br (.ne (.var "hv") (.lit 0)) 5287,   -- 5274
      .assign "v" (.var "hv"),   -- 5275
      .assign "hv" (.lit 0),   -- 5276
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5277
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5278
      .br (.ne (.var "sn") (.var "ov")) 5283,   -- 5279
      .assign "ov" (.var "sn"),   -- 5280
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5281
      .jmp 5279,   -- 5282
      .br (.eq (.var "ov") (.lit 1)) 5286,   -- 5283
      .prim "vnode_release(v)",   -- 5284
      .jmp 5286,   -- 5285
      .jmp 5287,   -- 5286
      .assign "h_" (.lit 0),   -- 5287
      .assign "h_" (.lit 0),   -- 5288
      .assign "h_" (.lit 0),   -- 5289
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 5369,   -- 5290
      .choose "ci" (.lit 2),   -- 5291
      .br (.eq (.var "ci") (.lit 0)) 5334,   -- 5292
      .assign "op" (.lit 6),   -- 5293
      .br (.ne (.var "hf") (.lit 0)) 5299,   -- 5294
      .assign "f" (.var "hf"),   -- 5295
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 5296
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 5297
      .jmp 5299,   -- 5298
      .assign "h_" (.lit 0),   -- 5299
      .assign "h_" (.lit 0),   -- 5300
      .assign "h_" (.lit 0),   -- 5301
      .assign "op" (.lit 8),   -- 5302
      .br (.ne (.var "hf") (.lit 0)) 5330,   -- 5303
      .assign "f" (.var "hf"),   -- 5304
      .assign "hf" (.lit 0),   -- 5305
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 5306
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5307
      .br (.ne (.var "sn") (.var "ov")) 5312,   -- 5308
      .assign "ov" (.var "sn"),   -- 5309
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5310
      .jmp 5308,   -- 5311
      .br (.ne (.var "ov") (.lit 1)) 5315,   -- 5312
      .jmp 5329,   -- 5313
      .jmp 5315,   -- 5314
      .prim "file_release(f)",   -- 5315
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 5316
      .br (.ne (.var "x") (.sym "NULL" 0)) 5328,   -- 5317
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 5318
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5319
      .br (.ne (.var "sn") (.var "ov")) 5324,   -- 5320
      .assign "ov" (.var "sn"),   -- 5321
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5322
      .jmp 5320,   -- 5323
      .br (.eq (.var "ov") (.lit 1)) 5327,   -- 5324
      .prim "vnode_release(x)",   -- 5325
      .jmp 5327,   -- 5326
      .jmp 5328,   -- 5327
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 5328
      .jmp 5330,   -- 5329
      .assign "h_" (.lit 0),   -- 5330
      .assign "h_" (.lit 0),   -- 5331
      .assign "h_" (.lit 0),   -- 5332
      .jmp 5334,   -- 5333
      .assign "cr" (.mul (.var "ci") (.sym "ERR(EMFILE)" 18446744073709551592)),   -- 5334
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 5368,   -- 5335
      .assign "op" (.lit 8),   -- 5336
      .br (.ne (.var "hf") (.lit 0)) 5364,   -- 5337
      .assign "f" (.var "hf"),   -- 5338
      .assign "hf" (.lit 0),   -- 5339
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 5340
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5341
      .br (.ne (.var "sn") (.var "ov")) 5346,   -- 5342
      .assign "ov" (.var "sn"),   -- 5343
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5344
      .jmp 5342,   -- 5345
      .br (.ne (.var "ov") (.lit 1)) 5349,   -- 5346
      .jmp 5363,   -- 5347
      .jmp 5349,   -- 5348
      .prim "file_release(f)",   -- 5349
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 5350
      .br (.ne (.var "x") (.sym "NULL" 0)) 5362,   -- 5351
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 5352
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5353
      .br (.ne (.var "sn") (.var "ov")) 5358,   -- 5354
      .assign "ov" (.var "sn"),   -- 5355
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5356
      .jmp 5354,   -- 5357
      .br (.eq (.var "ov") (.lit 1)) 5361,   -- 5358
      .prim "vnode_release(x)",   -- 5359
      .jmp 5361,   -- 5360
      .jmp 5362,   -- 5361
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 5362
      .jmp 5364,   -- 5363
      .assign "h_" (.lit 0),   -- 5364
      .assign "h_" (.lit 0),   -- 5365
      .assign "h_" (.lit 0),   -- 5366
      .jmp 5368,   -- 5367
      .jmp 5369,   -- 5368
      .jmp 5376,   -- 5369
      .br (.eq (.var "cr") (.sym "ERR(ENOENT)" 18446744073709551614)) 5376,   -- 5370
      .choose "cok" (.lit 2),   -- 5371
      .br (.ne (.var "cok") (.lit 0)) 5375,   -- 5372
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 5373
      .jmp 5375,   -- 5374
      .jmp 5376,   -- 5375
      .jmp 5595,   -- 5376
      .store (Ref.scalar "len") (.lit 0),   -- 5377
      .choose "fs" (.lit 2),   -- 5378
      .br (.eq (.var "fs") (.sym "NULL" 0)) 5382,   -- 5379
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 5380
      .jmp 5595,   -- 5381
      .assign "lim" (.sym "SCRATCH_LEN" 512),   -- 5382
      .br (.lt (.var "lim") (.var "n")) 5386,   -- 5383
      .assign "k" (.var "lim"),   -- 5384
      .jmp 5387,   -- 5385
      .assign "k" (.var "n"),   -- 5386
      .assign "n" (.var "k"),   -- 5387
      .assign "op" (.lit 2),   -- 5388
      .br (.eq (.var "hv") (.lit 0)) 5400,   -- 5389
      .choose "mv" (.lit 3),   -- 5390
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 5391
      .load "e" (Ref.at "ext" (.var "mv")),   -- 5392
      .br (.ne (.var "e") (.lit 0)) 5399,   -- 5393
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 5394
      .br (.eq (.var "ok") (.var "e")) 5398,   -- 5395
      .assign "hv" (.var "mv"),   -- 5396
      .jmp 5398,   -- 5397
      .jmp 5399,   -- 5398
      .jmp 5400,   -- 5399
      .assign "h_" (.lit 0),   -- 5400
      .assign "h_" (.lit 0),   -- 5401
      .assign "h_" (.lit 0),   -- 5402
      .assign "op" (.lit 1),   -- 5403
      .br (.ne (.var "hv") (.lit 0)) 5409,   -- 5404
      .assign "v" (.var "hv"),   -- 5405
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 5406
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 5407
      .jmp 5409,   -- 5408
      .assign "h_" (.lit 0),   -- 5409
      .assign "h_" (.lit 0),   -- 5410
      .assign "h_" (.lit 0),   -- 5411
      .assign "cwd" (.var "hv"),   -- 5412
      .assign "op" (.lit 14),   -- 5413
      .br (.ne (.var "hv") (.lit 0)) 5570,   -- 5414
      .assign "v" (.var "hv"),   -- 5415
      .choose "root" (.lit 4),   -- 5416
      .br (.ne (.var "root") (.lit 0)) 5420,   -- 5417
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 5418
      .jmp 5420,   -- 5419
      .br (.ne (.var "root") (.sym "NULL" 0)) 5568,   -- 5420
      .assign "cur" (.var "v"),   -- 5421
      .fetchAdd "_" (Ref.at "vcnt" (.var "cur")) (.lit 1),   -- 5422
      .assign "r" (.lit 0),   -- 5423
      .br (.ne (.var "cur") (.var "root")) 5549,   -- 5424
      .assign "dir" (.var "cur"),   -- 5425
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 5426
      .choose "sk" (.lit 4),   -- 5427
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 5441,   -- 5428
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 5429
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5430
      .br (.ne (.var "sn") (.var "ov")) 5435,   -- 5431
      .assign "ov" (.var "sn"),   -- 5432
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5433
      .jmp 5431,   -- 5434
      .br (.eq (.var "ov") (.lit 1)) 5438,   -- 5435
      .prim "vnode_release(dir)",   -- 5436
      .jmp 5438,   -- 5437
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 5438
      .jmp 5508,   -- 5439
      .jmp 5441,   -- 5440
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 5446,   -- 5441
      .assign "w" (.var "dir"),   -- 5442
      .assign "r" (.lit 0),   -- 5443
      .jmp 5508,   -- 5444
      .jmp 5446,   -- 5445
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 5470,   -- 5446
      .choose "m" (.lit 3),   -- 5447
      .br (.ne (.var "m") (.sym "NULL" 0)) 5469,   -- 5448
      .choose "x" (.lit 4),   -- 5449
      .br (.ne (.var "x") (.sym "NULL" 0)) 5453,   -- 5450
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5451
      .jmp 5453,   -- 5452
      .assign "c" (.var "x"),   -- 5453
      .br (.ne (.var "c") (.sym "NULL" 0)) 5467,   -- 5454
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 5455
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5456
      .br (.ne (.var "sn") (.var "ov")) 5461,   -- 5457
      .assign "ov" (.var "sn"),   -- 5458
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5459
      .jmp 5457,   -- 5460
      .br (.eq (.var "ov") (.lit 1)) 5464,   -- 5461
      .prim "vnode_release(dir)",   -- 5462
      .jmp 5464,   -- 5463
      .assign "dir" (.var "c"),   -- 5464
      .choose "m" (.lit 3),   -- 5465
      .jmp 5468,   -- 5466
      .assign "m" (.sym "NULL" 0),   -- 5467
      .jmp 5448,   -- 5468
      .jmp 5470,   -- 5469
      .choose "w" (.lit 4),   -- 5470
      .br (.ne (.var "w") (.lit 0)) 5475,   -- 5471
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 5472
      .assign "r" (.lit 0),   -- 5473
      .jmp 5476,   -- 5474
      .assign "r" (.lit 1),   -- 5475
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 5476
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5477
      .br (.ne (.var "sn") (.var "ov")) 5482,   -- 5478
      .assign "ov" (.var "sn"),   -- 5479
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5480
      .jmp 5478,   -- 5481
      .br (.eq (.var "ov") (.lit 1)) 5485,   -- 5482
      .prim "vnode_release(dir)",   -- 5483
      .jmp 5485,   -- 5484
      .br (.ne (.var "r") (.lit 0)) 5488,   -- 5485
      .jmp 5508,   -- 5486
      .jmp 5488,   -- 5487
      .choose "m" (.lit 3),   -- 5488
      .br (.ne (.var "m") (.sym "NULL" 0)) 5508,   -- 5489
      .choose "x" (.lit 4),   -- 5490
      .br (.ne (.var "x") (.sym "NULL" 0)) 5494,   -- 5491
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5492
      .jmp 5494,   -- 5493
      .assign "c" (.var "x"),   -- 5494
      .br (.ne (.var "c") (.sym "NULL" 0)) 5507,   -- 5495
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 5496
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5497
      .br (.ne (.var "sn") (.var "ov")) 5502,   -- 5498
      .assign "ov" (.var "sn"),   -- 5499
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5500
      .jmp 5498,   -- 5501
      .br (.eq (.var "ov") (.lit 1)) 5505,   -- 5502
      .prim "vnode_release(w)",   -- 5503
      .jmp 5505,   -- 5504
      .assign "w" (.var "c"),   -- 5505
      .jmp 5507,   -- 5506
      .jmp 5508,   -- 5507
      .br (.ne (.var "r") (.lit 0)) 5511,   -- 5508
      .jmp 5549,   -- 5509
      .jmp 5511,   -- 5510
      .choose "r" (.lit 2),   -- 5511
      .br (.ne (.var "r") (.lit 0)) 5524,   -- 5512
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 5513
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5514
      .br (.ne (.var "sn") (.var "ov")) 5519,   -- 5515
      .assign "ov" (.var "sn"),   -- 5516
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5517
      .jmp 5515,   -- 5518
      .br (.eq (.var "ov") (.lit 1)) 5522,   -- 5519
      .prim "vnode_release(w)",   -- 5520
      .jmp 5522,   -- 5521
      .jmp 5549,   -- 5522
      .jmp 5524,   -- 5523
      .choose "nd" (.lit 2),   -- 5524
      .br (.ne (.var "nd") (.lit 0)) 5538,   -- 5525
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 5526
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5527
      .br (.ne (.var "sn") (.var "ov")) 5532,   -- 5528
      .assign "ov" (.var "sn"),   -- 5529
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5530
      .jmp 5528,   -- 5531
      .br (.eq (.var "ov") (.lit 1)) 5535,   -- 5532
      .prim "vnode_release(w)",   -- 5533
      .jmp 5535,   -- 5534
      .assign "r" (.sym "ERR(ERANGE)" 1),   -- 5535
      .jmp 5549,   -- 5536
      .jmp 5538,   -- 5537
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5538
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5539
      .br (.ne (.var "sn") (.var "ov")) 5544,   -- 5540
      .assign "ov" (.var "sn"),   -- 5541
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5542
      .jmp 5540,   -- 5543
      .br (.eq (.var "ov") (.lit 1)) 5547,   -- 5544
      .prim "vnode_release(cur)",   -- 5545
      .jmp 5547,   -- 5546
      .assign "cur" (.var "w"),   -- 5547
      .jmp 5424,   -- 5548
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5549
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5550
      .br (.ne (.var "sn") (.var "ov")) 5555,   -- 5551
      .assign "ov" (.var "sn"),   -- 5552
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5553
      .jmp 5551,   -- 5554
      .br (.eq (.var "ov") (.lit 1)) 5558,   -- 5555
      .prim "vnode_release(cur)",   -- 5556
      .jmp 5558,   -- 5557
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 5558
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5559
      .br (.ne (.var "sn") (.var "ov")) 5564,   -- 5560
      .assign "ov" (.var "sn"),   -- 5561
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5562
      .jmp 5560,   -- 5563
      .br (.eq (.var "ov") (.lit 1)) 5567,   -- 5564
      .prim "vnode_release(root)",   -- 5565
      .jmp 5567,   -- 5566
      .jmp 5569,   -- 5567
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 5568
      .jmp 5570,   -- 5569
      .assign "h_" (.lit 0),   -- 5570
      .assign "h_" (.lit 0),   -- 5571
      .choose "cp" (.lit 18446744073709551616),   -- 5572
      .assign "cr" (.var "cp"),   -- 5573
      .assign "op" (.lit 3),   -- 5574
      .br (.ne (.var "hv") (.lit 0)) 5588,   -- 5575
      .assign "v" (.var "hv"),   -- 5576
      .assign "hv" (.lit 0),   -- 5577
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5578
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5579
      .br (.ne (.var "sn") (.var "ov")) 5584,   -- 5580
      .assign "ov" (.var "sn"),   -- 5581
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5582
      .jmp 5580,   -- 5583
      .br (.eq (.var "ov") (.lit 1)) 5587,   -- 5584
      .prim "vnode_release(v)",   -- 5585
      .jmp 5587,   -- 5586
      .jmp 5588,   -- 5587
      .assign "h_" (.lit 0),   -- 5588
      .assign "h_" (.lit 0),   -- 5589
      .assign "h_" (.lit 0),   -- 5590
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 5595,   -- 5591
      .store (Ref.scalar "len") (.var "cr"),   -- 5592
      .assign "cr" (.lit 0),   -- 5593
      .jmp 5595,   -- 5594
      .jmp 5596,   -- 5595
      .choose "again" (.lit 2),   -- 5596
      .jmp 2,   -- 5597
      .choose "op" (.lit 15),   -- 5598
      .br (.eq (.var "op") (.lit 0)) 5609,   -- 5599
      .br (.eq (.var "hv") (.lit 0)) 5608,   -- 5600
      .choose "mv" (.lit 3),   -- 5601
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 5602
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 5603
      .br (.eq (.var "ok") (.lit 0)) 5607,   -- 5604
      .assign "hv" (.var "mv"),   -- 5605
      .jmp 5607,   -- 5606
      .jmp 5608,   -- 5607
      .jmp 6294,   -- 5608
      .br (.eq (.var "op") (.lit 1)) 5616,   -- 5609
      .br (.ne (.var "hv") (.lit 0)) 5615,   -- 5610
      .assign "v" (.var "hv"),   -- 5611
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 5612
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 5613
      .jmp 5615,   -- 5614
      .jmp 6294,   -- 5615
      .br (.eq (.var "op") (.lit 2)) 5629,   -- 5616
      .br (.eq (.var "hv") (.lit 0)) 5628,   -- 5617
      .choose "mv" (.lit 3),   -- 5618
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 5619
      .load "e" (Ref.at "ext" (.var "mv")),   -- 5620
      .br (.ne (.var "e") (.lit 0)) 5627,   -- 5621
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 5622
      .br (.eq (.var "ok") (.var "e")) 5626,   -- 5623
      .assign "hv" (.var "mv"),   -- 5624
      .jmp 5626,   -- 5625
      .jmp 5627,   -- 5626
      .jmp 5628,   -- 5627
      .jmp 6294,   -- 5628
      .br (.eq (.var "op") (.lit 3)) 5644,   -- 5629
      .br (.ne (.var "hv") (.lit 0)) 5643,   -- 5630
      .assign "v" (.var "hv"),   -- 5631
      .assign "hv" (.lit 0),   -- 5632
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5633
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5634
      .br (.ne (.var "sn") (.var "ov")) 5639,   -- 5635
      .assign "ov" (.var "sn"),   -- 5636
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5637
      .jmp 5635,   -- 5638
      .br (.eq (.var "ov") (.lit 1)) 5642,   -- 5639
      .prim "vnode_release(v)",   -- 5640
      .jmp 5642,   -- 5641
      .jmp 5643,   -- 5642
      .jmp 6294,   -- 5643
      .br (.eq (.var "op") (.lit 4)) 5692,   -- 5644
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 5691,   -- 5645
      .assign "v" (.var "hv"),   -- 5646
      .choose "nf" (.lit 4),   -- 5647
      .br (.ne (.var "nf") (.lit 0)) 5655,   -- 5648
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 5649
      .br (.eq (.var "ok") (.lit 0)) 5653,   -- 5650
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 5651
      .jmp 5654,   -- 5652
      .assign "nf" (.lit 0),   -- 5653
      .jmp 5655,   -- 5654
      .br (.eq (.var "nf") (.sym "NULL" 0)) 5658,   -- 5655
      .jmp 5687,   -- 5656
      .jmp 5658,   -- 5657
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 5658
      .xchg "_" (Ref.at "fv" (.var "nf")) (.var "v"),   -- 5659
      .choose "r" (.lit 2),   -- 5660
      .br (.ne (.var "r") (.lit 0)) 5687,   -- 5661
      .load "ov" (Ref.at "frefs" (.var "nf")),   -- 5662
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5663
      .br (.ne (.var "sn") (.var "ov")) 5668,   -- 5664
      .assign "ov" (.var "sn"),   -- 5665
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5666
      .jmp 5664,   -- 5667
      .br (.ne (.var "ov") (.lit 1)) 5671,   -- 5668
      .jmp 5685,   -- 5669
      .jmp 5671,   -- 5670
      .prim "file_release(nf)",   -- 5671
      .xchg "x" (Ref.at "fv" (.var "nf")) (.sym "NULL" 0),   -- 5672
      .br (.ne (.var "x") (.sym "NULL" 0)) 5684,   -- 5673
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 5674
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5675
      .br (.ne (.var "sn") (.var "ov")) 5680,   -- 5676
      .assign "ov" (.var "sn"),   -- 5677
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5678
      .jmp 5676,   -- 5679
      .br (.eq (.var "ov") (.lit 1)) 5683,   -- 5680
      .prim "vnode_release(x)",   -- 5681
      .jmp 5683,   -- 5682
      .jmp 5684,   -- 5683
      .xchg "_" (Ref.at "flive" (.var "nf")) (.lit 0),   -- 5684
      .jmp 5687,   -- 5685
      .jmp 5687,   -- 5686
      .br (.and (.ne (.var "nf") (.lit 0)) (.eq (.var "r") (.lit 0))) 5690,   -- 5687
      .assign "hf" (.var "nf"),   -- 5688
      .jmp 5690,   -- 5689
      .jmp 5691,   -- 5690
      .jmp 6294,   -- 5691
      .br (.eq (.var "op") (.lit 5)) 5705,   -- 5692
      .br (.eq (.var "hf") (.lit 0)) 5704,   -- 5693
      .choose "nf" (.lit 4),   -- 5694
      .br (.ne (.var "nf") (.lit 0)) 5702,   -- 5695
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 5696
      .br (.eq (.var "ok") (.lit 0)) 5700,   -- 5697
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 5698
      .jmp 5701,   -- 5699
      .assign "nf" (.lit 0),   -- 5700
      .jmp 5702,   -- 5701
      .assign "hf" (.var "nf"),   -- 5702
      .jmp 5704,   -- 5703
      .jmp 6294,   -- 5704
      .br (.eq (.var "op") (.lit 6)) 5712,   -- 5705
      .br (.ne (.var "hf") (.lit 0)) 5711,   -- 5706
      .assign "f" (.var "hf"),   -- 5707
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 5708
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 5709
      .jmp 5711,   -- 5710
      .jmp 6294,   -- 5711
      .br (.eq (.var "op") (.lit 7)) 5725,   -- 5712
      .br (.eq (.var "hf") (.lit 0)) 5724,   -- 5713
      .choose "mf" (.lit 3),   -- 5714
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 5715
      .load "e" (Ref.at "fext" (.var "mf")),   -- 5716
      .br (.ne (.var "e") (.lit 0)) 5723,   -- 5717
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 5718
      .br (.eq (.var "ok") (.var "e")) 5722,   -- 5719
      .assign "hf" (.var "mf"),   -- 5720
      .jmp 5722,   -- 5721
      .jmp 5723,   -- 5722
      .jmp 5724,   -- 5723
      .jmp 6294,   -- 5724
      .br (.eq (.var "op") (.lit 8)) 5754,   -- 5725
      .br (.ne (.var "hf") (.lit 0)) 5753,   -- 5726
      .assign "f" (.var "hf"),   -- 5727
      .assign "hf" (.lit 0),   -- 5728
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 5729
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5730
      .br (.ne (.var "sn") (.var "ov")) 5735,   -- 5731
      .assign "ov" (.var "sn"),   -- 5732
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5733
      .jmp 5731,   -- 5734
      .br (.ne (.var "ov") (.lit 1)) 5738,   -- 5735
      .jmp 5752,   -- 5736
      .jmp 5738,   -- 5737
      .prim "file_release(f)",   -- 5738
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 5739
      .br (.ne (.var "x") (.sym "NULL" 0)) 5751,   -- 5740
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 5741
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5742
      .br (.ne (.var "sn") (.var "ov")) 5747,   -- 5743
      .assign "ov" (.var "sn"),   -- 5744
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5745
      .jmp 5743,   -- 5746
      .br (.eq (.var "ov") (.lit 1)) 5750,   -- 5747
      .prim "vnode_release(x)",   -- 5748
      .jmp 5750,   -- 5749
      .jmp 5751,   -- 5750
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 5751
      .jmp 5753,   -- 5752
      .jmp 6294,   -- 5753
      .br (.eq (.var "op") (.lit 9)) 5764,   -- 5754
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 5763,   -- 5755
      .assign "f" (.var "hf"),   -- 5756
      .load "x" (Ref.at "fv" (.var "f")),   -- 5757
      .br (.ne (.var "x") (.sym "NULL" 0)) 5761,   -- 5758
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5759
      .jmp 5761,   -- 5760
      .assign "hv" (.var "x"),   -- 5761
      .jmp 5763,   -- 5762
      .jmp 6294,   -- 5763
      .br (.eq (.var "op") (.lit 10)) 5809,   -- 5764
      .assign "at" (.var "hv"),   -- 5765
      .choose "nm" (.lit 3),   -- 5766
      .br (.ne (.var "nm") (.lit 0)) 5773,   -- 5767
      .cas "ok" (Ref.at "mlive" (.var "nm")) (.lit 0) (.lit 1),   -- 5768
      .br (.ne (.var "ok") (.lit 0)) 5772,   -- 5769
      .assign "nm" (.lit 0),   -- 5770
      .jmp 5772,   -- 5771
      .jmp 5773,   -- 5772
      .br (.eq (.var "nm") (.sym "NULL" 0)) 5776,   -- 5773
      .jmp 5808,   -- 5774
      .jmp 5776,   -- 5775
      .br (.ne (.var "at") (.sym "NULL" 0)) 5779,   -- 5776
      .fetchAdd "_" (Ref.at "vcnt" (.var "at")) (.lit 1),   -- 5777
      .jmp 5779,   -- 5778
      .choose "root" (.lit 4),   -- 5779
      .br (.ne (.var "root") (.lit 0)) 5786,   -- 5780
      .cas "ok" (Ref.at "vcnt" (.var "root")) (.lit 0) (.lit 1),   -- 5781
      .br (.ne (.var "ok") (.lit 0)) 5785,   -- 5782
      .assign "root" (.lit 0),   -- 5783
      .jmp 5785,   -- 5784
      .jmp 5786,   -- 5785
      .br (.eq (.var "root") (.lit 0)) 5789,   -- 5786
      .assign "r" (.lit 1),   -- 5787
      .jmp 5790,   -- 5788
      .assign "r" (.lit 0),   -- 5789
      .br (.ne (.var "r") (.lit 0)) 5806,   -- 5790
      .br (.ne (.var "at") (.sym "NULL" 0)) 5802,   -- 5791
      .load "ov" (Ref.at "vcnt" (.var "at")),   -- 5792
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5793
      .br (.ne (.var "sn") (.var "ov")) 5798,   -- 5794
      .assign "ov" (.var "sn"),   -- 5795
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5796
      .jmp 5794,   -- 5797
      .br (.eq (.var "ov") (.lit 1)) 5801,   -- 5798
      .prim "vnode_release(at)",   -- 5799
      .jmp 5801,   -- 5800
      .jmp 5802,   -- 5801
      .xchg "_" (Ref.at "mlive" (.var "nm")) (.lit 0),   -- 5802
      .assign "nm" (.sym "NULL" 0),   -- 5803
      .jmp 5808,   -- 5804
      .jmp 5806,   -- 5805
      .xchg "_" (Ref.at "mcov" (.var "nm")) (.var "at"),   -- 5806
      .xchg "_" (Ref.at "mroot" (.var "nm")) (.var "root"),   -- 5807
      .jmp 6294,   -- 5808
      .br (.eq (.var "op") (.lit 11)) 5819,   -- 5809
      .br (.eq (.var "hv") (.lit 0)) 5818,   -- 5810
      .choose "m" (.lit 3),   -- 5811
      .load "x" (Ref.at "mroot" (.var "m")),   -- 5812
      .br (.ne (.var "x") (.sym "NULL" 0)) 5816,   -- 5813
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5814
      .jmp 5816,   -- 5815
      .assign "hv" (.var "x"),   -- 5816
      .jmp 5818,   -- 5817
      .jmp 6294,   -- 5818
      .br (.eq (.var "op") (.lit 12)) 5829,   -- 5819
      .br (.eq (.var "hv") (.lit 0)) 5828,   -- 5820
      .choose "m" (.lit 3),   -- 5821
      .load "x" (Ref.at "mcov" (.var "m")),   -- 5822
      .br (.ne (.var "x") (.sym "NULL" 0)) 5826,   -- 5823
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5824
      .jmp 5826,   -- 5825
      .assign "hv" (.var "x"),   -- 5826
      .jmp 5828,   -- 5827
      .jmp 6294,   -- 5828
      .br (.eq (.var "op") (.lit 13)) 6138,   -- 5829
      .assign "ls" (.var "hv"),   -- 5830
      .choose "lk" (.lit 2),   -- 5831
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 5847,   -- 5832
      .choose "root" (.lit 4),   -- 5833
      .br (.ne (.var "root") (.lit 0)) 5837,   -- 5834
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 5835
      .jmp 5837,   -- 5836
      .br (.ne (.var "root") (.sym "NULL" 0)) 5846,   -- 5837
      .br (.ne (.var "ls") (.sym "NULL" 0)) 5842,   -- 5838
      .assign "start" (.var "ls"),   -- 5839
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 5840
      .jmp 5845,   -- 5841
      .choose "start" (.lit 3),   -- 5842
      .assign "start" (.add (.var "start") (.lit 1)),   -- 5843
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 5844
      .jmp 5846,   -- 5845
      .jmp 5857,   -- 5846
      .choose "m" (.lit 3),   -- 5847
      .load "x" (Ref.at "mroot" (.var "m")),   -- 5848
      .br (.ne (.var "x") (.sym "NULL" 0)) 5852,   -- 5849
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5850
      .jmp 5852,   -- 5851
      .assign "root" (.var "x"),   -- 5852
      .br (.ne (.var "root") (.sym "NULL" 0)) 5857,   -- 5853
      .assign "start" (.var "root"),   -- 5854
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 5855
      .jmp 5857,   -- 5856
      .br (.ne (.var "root") (.sym "NULL" 0)) 6120,   -- 5857
      .assign "stk" (.lit 0),   -- 5858
      .assign "cur" (.var "start"),   -- 5859
      .assign "nl" (.lit 0),   -- 5860
      .choose "wk" (.lit 2),   -- 5861
      .br (.ne (.var "wk") (.lit 0)) 5875,   -- 5862
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5863
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5864
      .br (.ne (.var "sn") (.var "ov")) 5869,   -- 5865
      .assign "ov" (.var "sn"),   -- 5866
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5867
      .jmp 5865,   -- 5868
      .br (.eq (.var "ov") (.lit 1)) 5872,   -- 5869
      .prim "vnode_release(cur)",   -- 5870
      .jmp 5872,   -- 5871
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 5872
      .assign "cur" (.var "root"),   -- 5873
      .jmp 5875,   -- 5874
      .br .tt 6089,   -- 5875
      .choose "wk" (.lit 5),   -- 5876
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 5914,   -- 5877
      .choose "lnk" (.lit 4),   -- 5878
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 5879
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 5884,   -- 5880
      .choose "lnk" (.lit 4),   -- 5881
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 5882
      .jmp 5880,   -- 5883
      .assign "stk" (.var "sq"),   -- 5884
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 5904,   -- 5885
      .choose "nd" (.lit 2),   -- 5886
      .br (.ne (.var "nd") (.lit 0)) 5900,   -- 5887
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5888
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5889
      .br (.ne (.var "sn") (.var "ov")) 5894,   -- 5890
      .assign "ov" (.var "sn"),   -- 5891
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5892
      .jmp 5890,   -- 5893
      .br (.eq (.var "ov") (.lit 1)) 5897,   -- 5894
      .prim "vnode_release(cur)",   -- 5895
      .jmp 5897,   -- 5896
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 5897
      .jmp 6089,   -- 5898
      .jmp 5903,   -- 5899
      .assign "w" (.var "cur"),   -- 5900
      .assign "r" (.lit 0),   -- 5901
      .jmp 6089,   -- 5902
      .jmp 5913,   -- 5903
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 5904
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5905
      .br (.ne (.var "sn") (.var "ov")) 5910,   -- 5906
      .assign "ov" (.var "sn"),   -- 5907
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5908
      .jmp 5906,   -- 5909
      .br (.eq (.var "ov") (.lit 1)) 5913,   -- 5910
      .prim "vnode_release(lnk)",   -- 5911
      .jmp 5913,   -- 5912
      .jmp 6088,   -- 5913
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 5927,   -- 5914
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5915
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5916
      .br (.ne (.var "sn") (.var "ov")) 5921,   -- 5917
      .assign "ov" (.var "sn"),   -- 5918
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5919
      .jmp 5917,   -- 5920
      .br (.eq (.var "ov") (.lit 1)) 5924,   -- 5921
      .prim "vnode_release(cur)",   -- 5922
      .jmp 5924,   -- 5923
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 5924
      .jmp 6089,   -- 5925
      .jmp 5927,   -- 5926
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 5940,   -- 5927
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5928
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5929
      .br (.ne (.var "sn") (.var "ov")) 5934,   -- 5930
      .assign "ov" (.var "sn"),   -- 5931
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5932
      .jmp 5930,   -- 5933
      .br (.eq (.var "ov") (.lit 1)) 5937,   -- 5934
      .prim "vnode_release(cur)",   -- 5935
      .jmp 5937,   -- 5936
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 5937
      .jmp 6089,   -- 5938
      .jmp 5940,   -- 5939
      .assign "dir" (.var "cur"),   -- 5940
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 5941
      .choose "sk" (.lit 4),   -- 5942
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 5956,   -- 5943
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 5944
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5945
      .br (.ne (.var "sn") (.var "ov")) 5950,   -- 5946
      .assign "ov" (.var "sn"),   -- 5947
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5948
      .jmp 5946,   -- 5949
      .br (.eq (.var "ov") (.lit 1)) 5953,   -- 5950
      .prim "vnode_release(dir)",   -- 5951
      .jmp 5953,   -- 5952
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 5953
      .jmp 6023,   -- 5954
      .jmp 5956,   -- 5955
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 5961,   -- 5956
      .assign "w" (.var "dir"),   -- 5957
      .assign "r" (.lit 0),   -- 5958
      .jmp 6023,   -- 5959
      .jmp 5961,   -- 5960
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 5985,   -- 5961
      .choose "m" (.lit 3),   -- 5962
      .br (.ne (.var "m") (.sym "NULL" 0)) 5984,   -- 5963
      .choose "x" (.lit 4),   -- 5964
      .br (.ne (.var "x") (.sym "NULL" 0)) 5968,   -- 5965
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5966
      .jmp 5968,   -- 5967
      .assign "c" (.var "x"),   -- 5968
      .br (.ne (.var "c") (.sym "NULL" 0)) 5982,   -- 5969
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 5970
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5971
      .br (.ne (.var "sn") (.var "ov")) 5976,   -- 5972
      .assign "ov" (.var "sn"),   -- 5973
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5974
      .jmp 5972,   -- 5975
      .br (.eq (.var "ov") (.lit 1)) 5979,   -- 5976
      .prim "vnode_release(dir)",   -- 5977
      .jmp 5979,   -- 5978
      .assign "dir" (.var "c"),   -- 5979
      .choose "m" (.lit 3),   -- 5980
      .jmp 5983,   -- 5981
      .assign "m" (.sym "NULL" 0),   -- 5982
      .jmp 5963,   -- 5983
      .jmp 5985,   -- 5984
      .choose "w" (.lit 4),   -- 5985
      .br (.ne (.var "w") (.lit 0)) 5990,   -- 5986
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 5987
      .assign "r" (.lit 0),   -- 5988
      .jmp 5991,   -- 5989
      .assign "r" (.lit 1),   -- 5990
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 5991
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5992
      .br (.ne (.var "sn") (.var "ov")) 5997,   -- 5993
      .assign "ov" (.var "sn"),   -- 5994
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5995
      .jmp 5993,   -- 5996
      .br (.eq (.var "ov") (.lit 1)) 6000,   -- 5997
      .prim "vnode_release(dir)",   -- 5998
      .jmp 6000,   -- 5999
      .br (.ne (.var "r") (.lit 0)) 6003,   -- 6000
      .jmp 6023,   -- 6001
      .jmp 6003,   -- 6002
      .choose "m" (.lit 3),   -- 6003
      .br (.ne (.var "m") (.sym "NULL" 0)) 6023,   -- 6004
      .choose "x" (.lit 4),   -- 6005
      .br (.ne (.var "x") (.sym "NULL" 0)) 6009,   -- 6006
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 6007
      .jmp 6009,   -- 6008
      .assign "c" (.var "x"),   -- 6009
      .br (.ne (.var "c") (.sym "NULL" 0)) 6022,   -- 6010
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 6011
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6012
      .br (.ne (.var "sn") (.var "ov")) 6017,   -- 6013
      .assign "ov" (.var "sn"),   -- 6014
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6015
      .jmp 6013,   -- 6016
      .br (.eq (.var "ov") (.lit 1)) 6020,   -- 6017
      .prim "vnode_release(w)",   -- 6018
      .jmp 6020,   -- 6019
      .assign "w" (.var "c"),   -- 6020
      .jmp 6022,   -- 6021
      .jmp 6023,   -- 6022
      .br (.ne (.var "r") (.lit 0)) 6035,   -- 6023
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 6024
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6025
      .br (.ne (.var "sn") (.var "ov")) 6030,   -- 6026
      .assign "ov" (.var "sn"),   -- 6027
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6028
      .jmp 6026,   -- 6029
      .br (.eq (.var "ov") (.lit 1)) 6033,   -- 6030
      .prim "vnode_release(cur)",   -- 6031
      .jmp 6033,   -- 6032
      .jmp 6089,   -- 6033
      .jmp 6035,   -- 6034
      .choose "fol" (.lit 2),   -- 6035
      .br (.ne (.var "fol") (.lit 0)) 6078,   -- 6036
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 6037
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 6060,   -- 6038
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 6039
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6040
      .br (.ne (.var "sn") (.var "ov")) 6045,   -- 6041
      .assign "ov" (.var "sn"),   -- 6042
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6043
      .jmp 6041,   -- 6044
      .br (.eq (.var "ov") (.lit 1)) 6048,   -- 6045
      .prim "vnode_release(w)",   -- 6046
      .jmp 6048,   -- 6047
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 6048
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6049
      .br (.ne (.var "sn") (.var "ov")) 6054,   -- 6050
      .assign "ov" (.var "sn"),   -- 6051
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6052
      .jmp 6050,   -- 6053
      .br (.eq (.var "ov") (.lit 1)) 6057,   -- 6054
      .prim "vnode_release(cur)",   -- 6055
      .jmp 6057,   -- 6056
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 6057
      .jmp 6089,   -- 6058
      .jmp 6060,   -- 6059
      .br (.lt (.lit 3) (.var "w")) 6062,   -- 6060
      .jmp 6060,   -- 6061
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 6062
      .choose "wk" (.lit 2),   -- 6063
      .br (.ne (.var "wk") (.lit 0)) 6077,   -- 6064
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 6065
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6066
      .br (.ne (.var "sn") (.var "ov")) 6071,   -- 6067
      .assign "ov" (.var "sn"),   -- 6068
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6069
      .jmp 6067,   -- 6070
      .br (.eq (.var "ov") (.lit 1)) 6074,   -- 6071
      .prim "vnode_release(cur)",   -- 6072
      .jmp 6074,   -- 6073
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 6074
      .assign "cur" (.var "root"),   -- 6075
      .jmp 6077,   -- 6076
      .jmp 6088,   -- 6077
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 6078
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6079
      .br (.ne (.var "sn") (.var "ov")) 6084,   -- 6080
      .assign "ov" (.var "sn"),   -- 6081
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6082
      .jmp 6080,   -- 6083
      .br (.eq (.var "ov") (.lit 1)) 6087,   -- 6084
      .prim "vnode_release(cur)",   -- 6085
      .jmp 6087,   -- 6086
      .assign "cur" (.var "w"),   -- 6087
      .jmp 5875,   -- 6088
      .br .tt 6110,   -- 6089
      .choose "lnk" (.lit 4),   -- 6090
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 6091
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 6096,   -- 6092
      .choose "lnk" (.lit 4),   -- 6093
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 6094
      .jmp 6092,   -- 6095
      .assign "stk" (.var "sq"),   -- 6096
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 6100,   -- 6097
      .jmp 6110,   -- 6098
      .jmp 6100,   -- 6099
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 6100
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6101
      .br (.ne (.var "sn") (.var "ov")) 6106,   -- 6102
      .assign "ov" (.var "sn"),   -- 6103
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6104
      .jmp 6102,   -- 6105
      .br (.eq (.var "ov") (.lit 1)) 6109,   -- 6106
      .prim "vnode_release(lnk)",   -- 6107
      .jmp 6109,   -- 6108
      .jmp 6089,   -- 6109
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 6110
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6111
      .br (.ne (.var "sn") (.var "ov")) 6116,   -- 6112
      .assign "ov" (.var "sn"),   -- 6113
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6114
      .jmp 6112,   -- 6115
      .br (.eq (.var "ov") (.lit 1)) 6119,   -- 6116
      .prim "vnode_release(root)",   -- 6117
      .jmp 6119,   -- 6118
      .jmp 6121,   -- 6119
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 6120
      .br (.ne (.var "ls") (.sym "NULL" 0)) 6134,   -- 6121
      .assign "v" (.var "hv"),   -- 6122
      .assign "hv" (.lit 0),   -- 6123
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 6124
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6125
      .br (.ne (.var "sn") (.var "ov")) 6130,   -- 6126
      .assign "ov" (.var "sn"),   -- 6127
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6128
      .jmp 6126,   -- 6129
      .br (.eq (.var "ov") (.lit 1)) 6133,   -- 6130
      .prim "vnode_release(v)",   -- 6131
      .jmp 6133,   -- 6132
      .jmp 6134,   -- 6133
      .br (.eq (.var "r") (.lit 0)) 6137,   -- 6134
      .assign "hv" (.var "w"),   -- 6135
      .jmp 6137,   -- 6136
      .jmp 6294,   -- 6137
      .br (.ne (.var "hv") (.lit 0)) 6294,   -- 6138
      .assign "v" (.var "hv"),   -- 6139
      .choose "root" (.lit 4),   -- 6140
      .br (.ne (.var "root") (.lit 0)) 6144,   -- 6141
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 6142
      .jmp 6144,   -- 6143
      .br (.ne (.var "root") (.sym "NULL" 0)) 6292,   -- 6144
      .assign "cur" (.var "v"),   -- 6145
      .fetchAdd "_" (Ref.at "vcnt" (.var "cur")) (.lit 1),   -- 6146
      .assign "r" (.lit 0),   -- 6147
      .br (.ne (.var "cur") (.var "root")) 6273,   -- 6148
      .assign "dir" (.var "cur"),   -- 6149
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 6150
      .choose "sk" (.lit 4),   -- 6151
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 6165,   -- 6152
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 6153
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6154
      .br (.ne (.var "sn") (.var "ov")) 6159,   -- 6155
      .assign "ov" (.var "sn"),   -- 6156
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6157
      .jmp 6155,   -- 6158
      .br (.eq (.var "ov") (.lit 1)) 6162,   -- 6159
      .prim "vnode_release(dir)",   -- 6160
      .jmp 6162,   -- 6161
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 6162
      .jmp 6232,   -- 6163
      .jmp 6165,   -- 6164
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 6170,   -- 6165
      .assign "w" (.var "dir"),   -- 6166
      .assign "r" (.lit 0),   -- 6167
      .jmp 6232,   -- 6168
      .jmp 6170,   -- 6169
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 6194,   -- 6170
      .choose "m" (.lit 3),   -- 6171
      .br (.ne (.var "m") (.sym "NULL" 0)) 6193,   -- 6172
      .choose "x" (.lit 4),   -- 6173
      .br (.ne (.var "x") (.sym "NULL" 0)) 6177,   -- 6174
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 6175
      .jmp 6177,   -- 6176
      .assign "c" (.var "x"),   -- 6177
      .br (.ne (.var "c") (.sym "NULL" 0)) 6191,   -- 6178
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 6179
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6180
      .br (.ne (.var "sn") (.var "ov")) 6185,   -- 6181
      .assign "ov" (.var "sn"),   -- 6182
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6183
      .jmp 6181,   -- 6184
      .br (.eq (.var "ov") (.lit 1)) 6188,   -- 6185
      .prim "vnode_release(dir)",   -- 6186
      .jmp 6188,   -- 6187
      .assign "dir" (.var "c"),   -- 6188
      .choose "m" (.lit 3),   -- 6189
      .jmp 6192,   -- 6190
      .assign "m" (.sym "NULL" 0),   -- 6191
      .jmp 6172,   -- 6192
      .jmp 6194,   -- 6193
      .choose "w" (.lit 4),   -- 6194
      .br (.ne (.var "w") (.lit 0)) 6199,   -- 6195
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 6196
      .assign "r" (.lit 0),   -- 6197
      .jmp 6200,   -- 6198
      .assign "r" (.lit 1),   -- 6199
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 6200
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6201
      .br (.ne (.var "sn") (.var "ov")) 6206,   -- 6202
      .assign "ov" (.var "sn"),   -- 6203
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6204
      .jmp 6202,   -- 6205
      .br (.eq (.var "ov") (.lit 1)) 6209,   -- 6206
      .prim "vnode_release(dir)",   -- 6207
      .jmp 6209,   -- 6208
      .br (.ne (.var "r") (.lit 0)) 6212,   -- 6209
      .jmp 6232,   -- 6210
      .jmp 6212,   -- 6211
      .choose "m" (.lit 3),   -- 6212
      .br (.ne (.var "m") (.sym "NULL" 0)) 6232,   -- 6213
      .choose "x" (.lit 4),   -- 6214
      .br (.ne (.var "x") (.sym "NULL" 0)) 6218,   -- 6215
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 6216
      .jmp 6218,   -- 6217
      .assign "c" (.var "x"),   -- 6218
      .br (.ne (.var "c") (.sym "NULL" 0)) 6231,   -- 6219
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 6220
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6221
      .br (.ne (.var "sn") (.var "ov")) 6226,   -- 6222
      .assign "ov" (.var "sn"),   -- 6223
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6224
      .jmp 6222,   -- 6225
      .br (.eq (.var "ov") (.lit 1)) 6229,   -- 6226
      .prim "vnode_release(w)",   -- 6227
      .jmp 6229,   -- 6228
      .assign "w" (.var "c"),   -- 6229
      .jmp 6231,   -- 6230
      .jmp 6232,   -- 6231
      .br (.ne (.var "r") (.lit 0)) 6235,   -- 6232
      .jmp 6273,   -- 6233
      .jmp 6235,   -- 6234
      .choose "r" (.lit 2),   -- 6235
      .br (.ne (.var "r") (.lit 0)) 6248,   -- 6236
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 6237
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6238
      .br (.ne (.var "sn") (.var "ov")) 6243,   -- 6239
      .assign "ov" (.var "sn"),   -- 6240
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6241
      .jmp 6239,   -- 6242
      .br (.eq (.var "ov") (.lit 1)) 6246,   -- 6243
      .prim "vnode_release(w)",   -- 6244
      .jmp 6246,   -- 6245
      .jmp 6273,   -- 6246
      .jmp 6248,   -- 6247
      .choose "nd" (.lit 2),   -- 6248
      .br (.ne (.var "nd") (.lit 0)) 6262,   -- 6249
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 6250
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6251
      .br (.ne (.var "sn") (.var "ov")) 6256,   -- 6252
      .assign "ov" (.var "sn"),   -- 6253
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6254
      .jmp 6252,   -- 6255
      .br (.eq (.var "ov") (.lit 1)) 6259,   -- 6256
      .prim "vnode_release(w)",   -- 6257
      .jmp 6259,   -- 6258
      .assign "r" (.sym "ERR(ERANGE)" 1),   -- 6259
      .jmp 6273,   -- 6260
      .jmp 6262,   -- 6261
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 6262
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6263
      .br (.ne (.var "sn") (.var "ov")) 6268,   -- 6264
      .assign "ov" (.var "sn"),   -- 6265
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6266
      .jmp 6264,   -- 6267
      .br (.eq (.var "ov") (.lit 1)) 6271,   -- 6268
      .prim "vnode_release(cur)",   -- 6269
      .jmp 6271,   -- 6270
      .assign "cur" (.var "w"),   -- 6271
      .jmp 6148,   -- 6272
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 6273
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6274
      .br (.ne (.var "sn") (.var "ov")) 6279,   -- 6275
      .assign "ov" (.var "sn"),   -- 6276
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6277
      .jmp 6275,   -- 6278
      .br (.eq (.var "ov") (.lit 1)) 6282,   -- 6279
      .prim "vnode_release(cur)",   -- 6280
      .jmp 6282,   -- 6281
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 6282
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6283
      .br (.ne (.var "sn") (.var "ov")) 6288,   -- 6284
      .assign "ov" (.var "sn"),   -- 6285
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6286
      .jmp 6284,   -- 6287
      .br (.eq (.var "ov") (.lit 1)) 6291,   -- 6288
      .prim "vnode_release(root)",   -- 6289
      .jmp 6291,   -- 6290
      .jmp 6293,   -- 6291
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 6292
      .jmp 6294,   -- 6293
      .jmp 0   -- 6294
    ]
-- END prog

def progN : Nat := 6295

set_option maxRecDepth 400000 in
theorem prog_eq : prog = progL := by decide +kernel

theorem progL_length : progL.length = progN := by decide +kernel

-- BEGIN phi
set_option maxRecDepth 100000 in
/-- Where vnode.lean's program stands while the joined one is at each
of its instructions. -/
def phiT : List Nat :=
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121, 122,
   123, 124, 125, 126, 127, 697, 0, 1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 1,
   1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146,
   147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 233,
   234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251,
   252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269,
   270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287,
   288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 316, 303, 304, 305,
   316, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323,
   324, 325, 326, 327, 328, 330, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341,
   343, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 359, 359,
   360, 361, 362, 364, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377,
   378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395,
   396, 397, 398, 399, 400, 401, 402, 403, 404, 406, 406, 407, 408, 409, 410, 411, 412, 413,
   414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431,
   432, 433, 434, 435, 436, 438, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449,
   450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 463, 463, 464, 465, 466, 467,
   468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485,
   486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 503,
   504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521,
   522, 523, 524, 524, 537, 538, 539, 540, 697, 0, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123,
   124, 125, 126, 127, 697, 0, 1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 158, 159,
   160, 161, 162, 163, 164, 165, 166, 697, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134,
   135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
   153, 154, 155, 156, 697, 0, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242,
   243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260,
   261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278,
   279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296,
   297, 298, 299, 300, 301, 316, 303, 304, 305, 316, 307, 308, 309, 310, 311, 312, 313, 314,
   315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 330, 330, 331, 332,
   333, 334, 335, 336, 337, 338, 339, 340, 341, 343, 343, 344, 345, 346, 347, 348, 349, 350,
   351, 352, 353, 354, 355, 356, 357, 359, 359, 360, 361, 362, 364, 364, 365, 366, 367, 368,
   369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386,
   387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404,
   406, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422,
   423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 438, 438, 439, 440,
   441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458,
   459, 460, 461, 463, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476,
   477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494,
   495, 496, 497, 498, 499, 500, 501, 503, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512,
   513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 524, 537, 538, 539, 540, 697, 0,
   1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 697, 0, 1, 109,
   110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165,
   166, 697, 0, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
   697, 0, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142,
   143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 233, 234,
   235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252,
   253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270,
   271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288,
   289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 316, 303, 304, 305, 316,
   307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324,
   325, 326, 327, 328, 330, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 343,
   343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 359, 359, 360,
   361, 362, 364, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378,
   379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396,
   397, 398, 399, 400, 401, 402, 403, 404, 406, 406, 407, 408, 409, 410, 411, 412, 413, 414,
   415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432,
   433, 434, 435, 436, 438, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450,
   451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 463, 463, 464, 465, 466, 467, 468,
   469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486,
   487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 503, 504,
   505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522,
   523, 524, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539,
   540, 697, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127,
   697, 0, 1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132,
   133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150,
   151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 233, 234, 235, 236, 237,
   238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255,
   256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273,
   274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291,
   292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 316, 303, 304, 305, 316, 307, 308, 309,
   310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327,
   328, 330, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 343, 343, 344, 345,
   346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 359, 359, 360, 361, 362, 364,
   364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381,
   382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399,
   400, 401, 402, 403, 404, 406, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417,
   418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435,
   436, 438, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453,
   454, 455, 456, 457, 458, 459, 460, 461, 463, 463, 464, 465, 466, 467, 468, 469, 470, 471,
   472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489,
   490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 503, 504, 505, 506, 507,
   508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 524,
   537, 538, 539, 540, 697, 0, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127,
   697, 0, 1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163,
   164, 165, 166, 697, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138,
   139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156,
   697, 0, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246,
   247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264,
   265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282,
   283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300,
   301, 316, 303, 304, 305, 316, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318,
   319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 330, 330, 331, 332, 333, 334, 335, 336,
   337, 338, 339, 340, 341, 343, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354,
   355, 356, 357, 359, 359, 360, 361, 362, 364, 364, 365, 366, 367, 368, 369, 370, 371, 372,
   373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390,
   391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 406, 406, 407, 408,
   409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426,
   427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 438, 438, 439, 440, 441, 442, 443, 444,
   445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 463,
   463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480,
   481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498,
   499, 500, 501, 503, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516,
   517, 518, 519, 520, 521, 522, 523, 524, 524, 537, 538, 539, 540, 697, 0, 1, 1, 1, 1, 1, 1,
   116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 697, 0, 1, 109, 110, 111, 112,
   113, 114, 697, 0, 1, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 697, 0, 1,
   1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1,
   129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146,
   147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 233, 234, 235, 236, 237, 238,
   239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256,
   257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274,
   275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292,
   293, 294, 295, 296, 297, 298, 299, 300, 301, 316, 303, 304, 305, 316, 307, 308, 309, 310,
   311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328,
   330, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 343, 343, 344, 345, 346,
   347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 359, 359, 360, 361, 362, 364, 364,
   365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382,
   383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400,
   401, 402, 403, 404, 406, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418,
   419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436,
   438, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454,
   455, 456, 457, 458, 459, 460, 461, 463, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472,
   473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490,
   491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 503, 504, 505, 506, 507, 508,
   509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 524, 525,
   526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 697, 0, 1, 1, 1,
   1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 697, 0, 1, 109, 110, 111, 112,
   113, 114, 697, 0, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 697, 0, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 129,
   130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147,
   148, 149, 150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 233, 234,
   235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252,
   253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270,
   271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288,
   289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 316, 303, 304, 305, 316,
   307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324,
   325, 326, 327, 328, 330, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 343,
   343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 359, 359, 360,
   361, 362, 364, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378,
   379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396,
   397, 398, 399, 400, 401, 402, 403, 404, 406, 406, 407, 408, 409, 410, 411, 412, 413, 414,
   415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432,
   433, 434, 435, 436, 438, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450,
   451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 463, 463, 464, 465, 466, 467, 468,
   469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486,
   487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 503, 504,
   505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522,
   523, 524, 524, 537, 538, 539, 540, 697, 0, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124,
   125, 126, 127, 697, 0, 1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 158, 159, 160,
   161, 162, 163, 164, 165, 166, 697, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135,
   136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153,
   154, 155, 156, 697, 0, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243,
   244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261,
   262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279,
   280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297,
   298, 299, 300, 301, 316, 303, 304, 305, 316, 307, 308, 309, 310, 311, 312, 313, 314, 315,
   316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 330, 330, 331, 332, 333,
   334, 335, 336, 337, 338, 339, 340, 341, 343, 343, 344, 345, 346, 347, 348, 349, 350, 351,
   352, 353, 354, 355, 356, 357, 359, 359, 360, 361, 362, 364, 364, 365, 366, 367, 368, 369,
   370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387,
   388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 406,
   406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423,
   424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 438, 438, 439, 440, 441,
   442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459,
   460, 461, 463, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477,
   478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495,
   496, 497, 498, 499, 500, 501, 503, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513,
   514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 524, 537, 538, 539, 540, 697, 0, 1, 1,
   1, 1, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 697, 0, 1, 109, 110,
   111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166,
   697, 0, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0,
   1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144,
   145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 233, 234, 235, 236,
   237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254,
   255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272,
   273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290,
   291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 316, 303, 304, 305, 316, 307, 308,
   309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326,
   327, 328, 330, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 343, 343, 344,
   345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 359, 359, 360, 361, 362,
   364, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380,
   381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398,
   399, 400, 401, 402, 403, 404, 406, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416,
   417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434,
   435, 436, 438, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452,
   453, 454, 455, 456, 457, 458, 459, 460, 461, 463, 463, 464, 465, 466, 467, 468, 469, 470,
   471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488,
   489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 503, 504, 505, 506,
   507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524,
   524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 697, 0,
   1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 1,
   1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249,
   250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267,
   268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285,
   286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 316, 303,
   304, 305, 316, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321,
   322, 323, 324, 325, 326, 327, 328, 330, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339,
   340, 341, 343, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357,
   359, 359, 360, 361, 362, 364, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375,
   376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393,
   394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 406, 406, 407, 408, 409, 410, 411,
   412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429,
   430, 431, 432, 433, 434, 435, 436, 438, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447,
   448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 463, 463, 464, 465,
   466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483,
   484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501,
   503, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519,
   520, 521, 522, 523, 524, 524, 537, 538, 539, 540, 697, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37,
   38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 13, 14, 15, 16, 17, 18, 697, 0, 1, 33,
   34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 20, 21, 22, 23, 24, 25, 26,
   27, 28, 29, 30, 31, 697, 0, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697,
   0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240,
   241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258,
   259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276,
   277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294,
   295, 296, 297, 298, 299, 300, 301, 316, 303, 304, 305, 316, 307, 308, 309, 310, 311, 312,
   313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 330, 330,
   331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 343, 343, 344, 345, 346, 347, 348,
   349, 350, 351, 352, 353, 354, 355, 356, 357, 359, 359, 360, 361, 362, 364, 364, 365, 366,
   367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384,
   385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402,
   403, 404, 406, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420,
   421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 438, 438,
   439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456,
   457, 458, 459, 460, 461, 463, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474,
   475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492,
   493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 503, 504, 505, 506, 507, 508, 509, 510,
   511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 524, 537, 538, 539,
   540, 697, 0, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 697, 0, 1,
   109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165,
   166, 697, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141,
   141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1,
   1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249,
   250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267,
   268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285,
   286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 316, 303,
   304, 305, 316, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321,
   322, 323, 324, 325, 326, 327, 328, 330, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339,
   340, 341, 343, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357,
   359, 359, 360, 361, 362, 364, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375,
   376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393,
   394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 406, 406, 407, 408, 409, 410, 411,
   412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429,
   430, 431, 432, 433, 434, 435, 436, 438, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447,
   448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 463, 463, 464, 465,
   466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483,
   484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501,
   503, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519,
   520, 521, 522, 523, 524, 524, 537, 538, 539, 540, 697, 0, 1, 1, 1, 1, 1, 1, 116, 117, 118,
   119, 120, 121, 122, 123, 124, 125, 126, 127, 697, 0, 1, 109, 110, 111, 112, 113, 114, 697, 0,
   1, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 697, 0, 1, 1, 1, 1, 1, 1, 1,
   33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 129, 130, 131,
   132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149,
   150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241,
   242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259,
   260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277,
   278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295,
   296, 297, 298, 299, 300, 301, 316, 303, 304, 305, 316, 307, 308, 309, 310, 311, 312, 313,
   314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 330, 330, 331,
   332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 343, 343, 344, 345, 346, 347, 348, 349,
   350, 351, 352, 353, 354, 355, 356, 357, 359, 359, 360, 361, 362, 364, 364, 365, 366, 367,
   368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385,
   386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403,
   404, 406, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421,
   422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 438, 438, 439,
   440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457,
   458, 459, 460, 461, 463, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475,
   476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493,
   494, 495, 496, 497, 498, 499, 500, 501, 503, 503, 504, 505, 506, 507, 508, 509, 510, 511,
   512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 524, 525, 526, 527, 528,
   529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 697, 0, 1, 1, 1, 1, 1, 1, 33, 34,
   35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37,
   38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40,
   41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43,
   44, 45, 46, 697, 0, 1, 1, 1, 1, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 61, 62,
   63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85,
   86, 87, 88, 90, 90, 91, 92, 93, 94, 697, 0, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
   43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 129, 130, 131,
   132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149,
   150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135,
   136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153,
   154, 155, 156, 697, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 20,
   21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 697, 0, 1, 13, 14, 15, 16, 17, 18, 697, 0, 1, 1,
   541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558,
   559, 560, 561, 562, 563, 564, 565, 566, 568, 568, 569, 570, 571, 573, 573, 574, 575, 576,
   577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594,
   595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612,
   613, 615, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630,
   631, 632, 633, 634, 635, 636, 638, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648,
   649, 651, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 665, 665, 666,
   667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684,
   685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 0, 1, 1, 1, 33, 34, 35, 36,
   37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8,
   9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
   32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
   55, 56, 57, 58, 59, 61, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 74, 75, 76, 77,
   78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
   101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
   119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136,
   137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154,
   155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172,
   173, 174, 175, 176, 177, 179, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190,
   191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 209,
   209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226,
   227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244,
   245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262,
   263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280,
   281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298,
   299, 300, 301, 316, 303, 304, 305, 316, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316,
   317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 330, 330, 331, 332, 333, 334,
   335, 336, 337, 338, 339, 340, 341, 343, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352,
   353, 354, 355, 356, 357, 359, 359, 360, 361, 362, 364, 364, 365, 366, 367, 368, 369, 370,
   371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388,
   389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 406, 406,
   407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424,
   425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 438, 438, 439, 440, 441, 442,
   443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460,
   461, 463, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478,
   479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496,
   497, 498, 499, 500, 501, 503, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514,
   515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532,
   533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550,
   551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 568, 568,
   569, 570, 571, 573, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586,
   587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604,
   605, 606, 607, 608, 609, 610, 611, 612, 613, 615, 615, 616, 617, 618, 619, 620, 621, 622,
   623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 638, 638, 639, 640,
   641, 642, 643, 644, 645, 646, 647, 648, 649, 651, 651, 652, 653, 654, 655, 656, 657, 658,
   659, 660, 661, 662, 663, 665, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676,
   677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694,
   695, 696, 697]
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
  x == "nl" || x == "fol" || x == "lnk" || x == "sq" || x == "stk" || x == "_"

/-- The map: vnode.lean's words and locals kept, a place by the
table. -/
def m : RMap := { keepW := keptW, keepL := keptL, φ := fun p => phiT.getD p 698 }

/-- `phiT` as a trie (model/Trie.lean), for the kernel's evaluation.
Printed by `#eval IO.println (Tr.ofList phiT.toArray).src`. -/
-- BEGIN trie
def phiTr : Tr Nat :=
  (.node (some 0) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some
  697) (.node (some 143) (.node (some 272) (.node (some 400) (.node (some 275) (.node (some 383)
  (.node (some 138) (.node (some 291) .nil .nil) (.node (some 546) .nil .nil)) (.node (some 408)
  (.node (some 529) .nil .nil) .nil)) (.node (some 483) (.node (some 277) (.node (some 422) .nil
  .nil) .nil) (.node (some 516) (.node (some 34) .nil .nil) .nil))) (.node (some 0) (.node (some
  1) (.node (some 466) (.node (some 0) .nil .nil) .nil) (.node (some 260) (.node (some 1) .nil
  .nil) .nil)) (.node (some 359) (.node (some 1) (.node (some 274) .nil .nil) .nil) (.node (some
  432) (.node (some 290) .nil .nil) .nil)))) (.node (some 539) (.node (some 403) (.node (some
  511) (.node (some 338) (.node (some 419) .nil .nil) (.node (some 674) .nil .nil)) (.node (some
  1) (.node (some 74) .nil .nil) .nil)) (.node (some 1) (.node (some 406) (.node (some 697) .nil
  .nil) .nil) (.node (some 304) (.node (some 162) .nil .nil) .nil))) (.node (some 255) (.node
  (some 355) (.node (some 114) (.node (some 294) .nil .nil) .nil) (.node (some 388) (.node (some
  630) .nil .nil) .nil)) (.node (some 486) (.node (some 280) (.node (some 402) .nil .nil) .nil)
  (.node (some 17) (.node (some 418) .nil .nil) .nil))))) (.node (some 336) (.node (some 464)
  (.node (some 339) (.node (some 447) (.node (some 274) (.node (some 355) .nil .nil) (.node
  (some 610) .nil .nil)) (.node (some 472) (.node (some 35) .nil .nil) .nil)) (.node (some 0)
  (.node (some 341) (.node (some 486) .nil .nil) .nil) (.node (some 240) (.node (some 98) .nil
  .nil) .nil))) (.node (some 43) (.node (some 291) (.node (some 529) (.node (some 1) .nil .nil)
  .nil) (.node (some 324) (.node (some 566) .nil .nil) .nil)) (.node (some 422) (.node (some
  146) (.node (some 338) .nil .nil) .nil) (.node (some 496) (.node (some 354) .nil .nil)
  .nil)))) (.node (some 141) (.node (some 467) (.node (some 1) (.node (some 402) (.node (some
  483) .nil .nil) .nil) (.node (some 0) (.node (some 137) .nil .nil) .nil)) (.node (some 294)
  (.node (some 469) (.node (some 138) .nil .nil) .nil) (.node (some 368) (.node (some 226) .nil
  .nil) .nil))) (.node (some 319) (.node (some 419) (.node (some 148) (.node (some 359) .nil
  .nil) .nil) (.node (some 452) (.node (some 694) .nil .nil) .nil)) (.node (some 697) (.node
  (some 344) (.node (some 466) .nil .nil) .nil) (.node (some 1) (.node (some 482) .nil .nil)
  .nil)))))) (.node (some 240) (.node (some 304) (.node (some 432) (.node (some 307) (.node
  (some 415) (.node (some 242) (.node (some 323) .nil .nil) (.node (some 578) .nil .nil)) (.node
  (some 440) (.node (some 45) .nil .nil) .nil)) (.node (some 515) (.node (some 309) (.node (some
  454) .nil .nil) .nil) (.node (some 1) (.node (some 66) .nil .nil) .nil))) (.node (some 1)
  (.node (some 259) (.node (some 498) (.node (some 1) .nil .nil) .nil) (.node (some 292) (.node
  (some 16) .nil .nil) .nil)) (.node (some 390) (.node (some 161) (.node (some 316) .nil .nil)
  .nil) (.node (some 464) (.node (some 322) .nil .nil) .nil)))) (.node (some 1) (.node (some
  435) (.node (some 0) (.node (some 370) (.node (some 451) .nil .nil) .nil) (.node (some 159)
  (.node (some 38) .nil .nil) .nil)) (.node (some 262) (.node (some 438) (.node (some 1) .nil
  .nil) .nil) (.node (some 336) (.node (some 194) .nil .nil) .nil))) (.node (some 287) (.node
  (some 387) (.node (some 37) (.node (some 326) .nil .nil) .nil) (.node (some 420) (.node (some
  662) .nil .nil) .nil)) (.node (some 518) (.node (some 312) (.node (some 434) .nil .nil) .nil)
  (.node (some 30) (.node (some 450) .nil .nil) .nil))))) (.node (some 368) (.node (some 496)
  (.node (some 371) (.node (some 479) (.node (some 316) (.node (some 387) .nil .nil) (.node
  (some 642) .nil .nil)) (.node (some 504) (.node (some 46) .nil .nil) .nil)) (.node (some 1)
  (.node (some 373) (.node (some 518) .nil .nil) .nil) (.node (some 272) (.node (some 130) .nil
  .nil) .nil))) (.node (some 151) (.node (some 323) (.node (some 46) (.node (some 262) .nil
  .nil) .nil) (.node (some 356) (.node (some 598) .nil .nil) .nil)) (.node (some 454) (.node
  (some 248) (.node (some 370) .nil .nil) .nil) (.node (some 539) (.node (some 386) .nil .nil)
  .nil)))) (.node (some 243) (.node (some 499) (.node (some 130) (.node (some 434) (.node (some
  515) .nil .nil) .nil) (.node (some 156) (.node (some 135) .nil .nil) .nil)) (.node (some 326)
  (.node (some 501) (.node (some 242) .nil .nil) .nil) (.node (some 400) (.node (some 258) .nil
  .nil) .nil))) (.node (some 351) (.node (some 451) (.node (some 245) (.node (some 390) .nil
  .nil) .nil) (.node (some 484) (.node (some 2) .nil .nil) .nil)) (.node (some 1) (.node (some
  376) (.node (some 498) .nil .nil) .nil) (.node (some 259) (.node (some 514) .nil .nil)
  .nil))))))) (.node (some 1) (.node (some 1) (.node (some 288) (.node (some 416) (.node (some
  291) (.node (some 399) (.node (some 154) (.node (some 307) .nil .nil) (.node (some 562) .nil
  .nil)) (.node (some 424) (.node (some 1) .nil .nil) .nil)) (.node (some 499) (.node (some 293)
  (.node (some 438) .nil .nil) .nil) (.node (some 531) (.node (some 50) .nil .nil) .nil)))
  (.node (some 125) (.node (some 243) (.node (some 482) (.node (some 159) .nil .nil) .nil)
  (.node (some 276) (.node (some 22) .nil .nil) .nil)) (.node (some 374) (.node (some 109)
  (.node (some 290) .nil .nil) .nil) (.node (some 448) (.node (some 316) .nil .nil) .nil))))
  (.node (some 126) (.node (some 419) (.node (some 526) (.node (some 354) (.node (some 435) .nil
  .nil) (.node (some 690) .nil .nil)) (.node (some 1) (.node (some 90) .nil .nil) .nil)) (.node
  (some 246) (.node (some 421) (.node (some 1) .nil .nil) .nil) (.node (some 320) (.node (some
  179) .nil .nil) .nil))) (.node (some 271) (.node (some 371) (.node (some 166) (.node (some
  310) .nil .nil) .nil) (.node (some 404) (.node (some 646) .nil .nil) .nil)) (.node (some 503)
  (.node (some 296) (.node (some 418) .nil .nil) .nil) (.node (some 44) (.node (some 434) .nil
  .nil) .nil))))) (.node (some 352) (.node (some 480) (.node (some 355) (.node (some 463) (.node
  (some 290) (.node (some 371) .nil .nil) (.node (some 626) .nil .nil)) (.node (some 488) (.node
  (some 1) .nil .nil) .nil)) (.node (some 159) (.node (some 357) (.node (some 503) .nil .nil)
  .nil) (.node (some 256) (.node (some 114) .nil .nil) .nil))) (.node (some 135) (.node (some
  307) (.node (some 1) (.node (some 246) .nil .nil) .nil) (.node (some 340) (.node (some 582)
  .nil .nil) .nil)) (.node (some 438) (.node (some 1) (.node (some 354) .nil .nil) .nil) (.node
  (some 512) (.node (some 370) .nil .nil) .nil)))) (.node (some 697) (.node (some 483) (.node
  (some 109) (.node (some 418) (.node (some 499) .nil .nil) .nil) (.node (some 141) (.node (some
  153) .nil .nil) .nil)) (.node (some 310) (.node (some 485) (.node (some 154) .nil .nil) .nil)
  (.node (some 384) (.node (some 242) .nil .nil) .nil))) (.node (some 335) (.node (some 435)
  (.node (some 1) (.node (some 374) .nil .nil) .nil) (.node (some 468) (.node (some 41) .nil
  .nil) .nil)) (.node (some 1) (.node (some 360) (.node (some 482) .nil .nil) .nil) (.node (some
  243) (.node (some 498) .nil .nil) .nil)))))) (.node (some 256) (.node (some 320) (.node (some
  448) (.node (some 323) (.node (some 431) (.node (some 258) (.node (some 339) .nil .nil) (.node
  (some 594) .nil .nil)) (.node (some 456) (.node (some 40) .nil .nil) .nil)) (.node (some 0)
  (.node (some 325) (.node (some 470) .nil .nil) .nil) (.node (some 0) (.node (some 82) .nil
  .nil) .nil))) (.node (some 1) (.node (some 275) (.node (some 514) (.node (some 144) .nil .nil)
  .nil) (.node (some 308) (.node (some 550) .nil .nil) .nil)) (.node (some 406) (.node (some
  130) (.node (some 322) .nil .nil) .nil) (.node (some 480) (.node (some 338) .nil .nil)
  .nil)))) (.node (some 1) (.node (some 451) (.node (some 43) (.node (some 386) (.node (some
  467) .nil .nil) .nil) (.node (some 1) (.node (some 110) .nil .nil) .nil)) (.node (some 278)
  (.node (some 453) (.node (some 46) .nil .nil) .nil) (.node (some 352) (.node (some 210) .nil
  .nil) .nil))) (.node (some 303) (.node (some 403) (.node (some 132) (.node (some 343) .nil
  .nil) .nil) (.node (some 436) (.node (some 678) .nil .nil) .nil)) (.node (some 1) (.node (some
  328) (.node (some 450) .nil .nil) .nil) (.node (some 44) (.node (some 466) .nil .nil)
  .nil))))) (.node (some 384) (.node (some 512) (.node (some 387) (.node (some 495) (.node (some
  322) (.node (some 403) .nil .nil) (.node (some 658) .nil .nil)) (.node (some 520) (.node (some
  57) .nil .nil) .nil)) (.node (some 144) (.node (some 389) (.node (some 1) .nil .nil) .nil)
  (.node (some 288) (.node (some 146) .nil .nil) .nil))) (.node (some 239) (.node (some 339)
  (.node (some 120) (.node (some 278) .nil .nil) .nil) (.node (some 372) (.node (some 615) .nil
  .nil) .nil)) (.node (some 470) (.node (some 264) (.node (some 386) .nil .nil) .nil) (.node
  (some 40) (.node (some 402) .nil .nil) .nil)))) (.node (some 259) (.node (some 515) (.node
  (some 146) (.node (some 450) (.node (some 0) .nil .nil) .nil) (.node (some 244) (.node (some
  151) .nil .nil) .nil)) (.node (some 343) (.node (some 517) (.node (some 258) .nil .nil) .nil)
  (.node (some 416) (.node (some 274) .nil .nil) .nil))) (.node (some 367) (.node (some 467)
  (.node (some 261) (.node (some 406) .nil .nil) .nil) (.node (some 500) (.node (some 18) .nil
  .nil) .nil)) (.node (some 46) (.node (some 392) (.node (some 514) .nil .nil) .nil) (.node
  (some 275) (.node (some 530) .nil .nil) .nil)))))))) (.node (some 120) (.node (some 114)
  (.node (some 151) (.node (some 280) (.node (some 408) (.node (some 283) (.node (some 391)
  (.node (some 146) (.node (some 299) .nil .nil) (.node (some 554) .nil .nil)) (.node (some 416)
  (.node (some 537) .nil .nil) .nil)) (.node (some 491) (.node (some 285) (.node (some 430) .nil
  .nil) .nil) (.node (some 524) (.node (some 42) .nil .nil) .nil))) (.node (some 117) (.node
  (some 235) (.node (some 474) (.node (some 697) .nil .nil) .nil) (.node (some 268) (.node (some
  1) .nil .nil) .nil)) (.node (some 366) (.node (some 123) (.node (some 282) .nil .nil) .nil)
  (.node (some 440) (.node (some 298) .nil .nil) .nil)))) (.node (some 118) (.node (some 411)
  (.node (some 519) (.node (some 346) (.node (some 427) .nil .nil) (.node (some 682) .nil .nil))
  (.node (some 122) (.node (some 81) .nil .nil) .nil)) (.node (some 238) (.node (some 413)
  (.node (some 114) .nil .nil) .nil) (.node (some 312) (.node (some 170) .nil .nil) .nil)))
  (.node (some 263) (.node (some 364) (.node (some 158) (.node (some 316) .nil .nil) .nil)
  (.node (some 396) (.node (some 638) .nil .nil) .nil)) (.node (some 494) (.node (some 288)
  (.node (some 410) .nil .nil) .nil) (.node (some 36) (.node (some 426) .nil .nil) .nil)))))
  (.node (some 344) (.node (some 472) (.node (some 347) (.node (some 455) (.node (some 282)
  (.node (some 364) .nil .nil) (.node (some 618) .nil .nil)) (.node (some 480) (.node (some 43)
  .nil .nil) .nil)) (.node (some 697) (.node (some 349) (.node (some 494) .nil .nil) .nil)
  (.node (some 248) (.node (some 106) .nil .nil) .nil))) (.node (some 1) (.node (some 299)
  (.node (some 537) (.node (some 238) .nil .nil) .nil) (.node (some 332) (.node (some 574) .nil
  .nil) .nil)) (.node (some 430) (.node (some 154) (.node (some 346) .nil .nil) .nil) (.node
  (some 504) (.node (some 362) .nil .nil) .nil)))) (.node (some 149) (.node (some 475) (.node
  (some 123) (.node (some 410) (.node (some 491) .nil .nil) .nil) (.node (some 132) (.node (some
  145) .nil .nil) .nil)) (.node (some 316) (.node (some 477) (.node (some 146) .nil .nil) .nil)
  (.node (some 376) (.node (some 234) .nil .nil) .nil))) (.node (some 327) (.node (some 427)
  (.node (some 156) (.node (some 366) .nil .nil) .nil) (.node (some 460) (.node (some 33) .nil
  .nil) .nil)) (.node (some 114) (.node (some 352) (.node (some 474) .nil .nil) .nil) (.node
  (some 235) (.node (some 490) .nil .nil) .nil)))))) (.node (some 248) (.node (some 312) (.node
  (some 440) (.node (some 315) (.node (some 423) (.node (some 250) (.node (some 331) .nil .nil)
  (.node (some 586) .nil .nil)) (.node (some 448) (.node (some 1) .nil .nil) .nil)) (.node (some
  523) (.node (some 317) (.node (some 463) .nil .nil) .nil) (.node (some 40) (.node (some 74)
  .nil .nil) .nil))) (.node (some 162) (.node (some 267) (.node (some 506) (.node (some 136)
  .nil .nil) .nil) (.node (some 300) (.node (some 542) .nil .nil) .nil)) (.node (some 398)
  (.node (some 1) (.node (some 314) .nil .nil) .nil) (.node (some 472) (.node (some 330) .nil
  .nil) .nil)))) (.node (some 164) (.node (some 443) (.node (some 35) (.node (some 378) (.node
  (some 459) .nil .nil) .nil) (.node (some 697) (.node (some 46) .nil .nil) .nil)) (.node (some
  270) (.node (some 445) (.node (some 38) .nil .nil) .nil) (.node (some 344) (.node (some 202)
  .nil .nil) .nil))) (.node (some 295) (.node (some 395) (.node (some 45) (.node (some 334) .nil
  .nil) .nil) (.node (some 428) (.node (some 670) .nil .nil) .nil)) (.node (some 537) (.node
  (some 320) (.node (some 442) .nil .nil) .nil) (.node (some 36) (.node (some 458) .nil .nil)
  .nil))))) (.node (some 376) (.node (some 504) (.node (some 379) (.node (some 487) (.node (some
  314) (.node (some 395) .nil .nil) (.node (some 651) .nil .nil)) (.node (some 512) (.node (some
  49) .nil .nil) .nil)) (.node (some 136) (.node (some 381) (.node (some 537) .nil .nil) .nil)
  (.node (some 280) (.node (some 138) .nil .nil) .nil))) (.node (some 1) (.node (some 331)
  (.node (some 1) (.node (some 270) .nil .nil) .nil) (.node (some 364) (.node (some 606) .nil
  .nil) .nil)) (.node (some 463) (.node (some 256) (.node (some 378) .nil .nil) .nil) (.node
  (some 1) (.node (some 394) .nil .nil) .nil)))) (.node (some 251) (.node (some 507) (.node
  (some 138) (.node (some 442) (.node (some 523) .nil .nil) .nil) (.node (some 236) (.node (some
  143) .nil .nil) .nil)) (.node (some 334) (.node (some 509) (.node (some 250) .nil .nil) .nil)
  (.node (some 408) (.node (some 266) .nil .nil) .nil))) (.node (some 359) (.node (some 459)
  (.node (some 253) (.node (some 398) .nil .nil) .nil) (.node (some 492) (.node (some 10) .nil
  .nil) .nil)) (.node (some 38) (.node (some 384) (.node (some 506) .nil .nil) .nil) (.node
  (some 267) (.node (some 522) .nil .nil) .nil))))))) (.node (some 135) (.node (some 1) (.node
  (some 296) (.node (some 424) (.node (some 299) (.node (some 407) (.node (some 234) (.node
  (some 315) .nil .nil) (.node (some 570) .nil .nil)) (.node (some 432) (.node (some 37) .nil
  .nil) .nil)) (.node (some 507) (.node (some 301) (.node (some 446) .nil .nil) .nil) (.node
  (some 539) (.node (some 58) .nil .nil) .nil))) (.node (some 111) (.node (some 251) (.node
  (some 490) (.node (some 697) .nil .nil) .nil) (.node (some 284) (.node (some 30) .nil .nil)
  .nil)) (.node (some 382) (.node (some 1) (.node (some 298) .nil .nil) .nil) (.node (some 456)
  (.node (some 314) .nil .nil) .nil)))) (.node (some 112) (.node (some 427) (.node (some 534)
  (.node (some 362) (.node (some 443) .nil .nil) .nil) (.node (some 0) (.node (some 1) .nil
  .nil) .nil)) (.node (some 254) (.node (some 429) (.node (some 165) .nil .nil) .nil) (.node
  (some 328) (.node (some 186) .nil .nil) .nil))) (.node (some 279) (.node (some 379) (.node
  (some 1) (.node (some 318) .nil .nil) .nil) (.node (some 412) (.node (some 654) .nil .nil)
  .nil)) (.node (some 510) (.node (some 304) (.node (some 426) .nil .nil) .nil) (.node (some 22)
  (.node (some 442) .nil .nil) .nil))))) (.node (some 360) (.node (some 488) (.node (some 364)
  (.node (some 471) (.node (some 298) (.node (some 379) .nil .nil) (.node (some 634) .nil .nil))
  (.node (some 496) (.node (some 38) .nil .nil) .nil)) (.node (some 697) (.node (some 365)
  (.node (some 510) .nil .nil) .nil) (.node (some 264) (.node (some 122) .nil .nil) .nil)))
  (.node (some 143) (.node (some 315) (.node (some 38) (.node (some 254) .nil .nil) .nil) (.node
  (some 348) (.node (some 590) .nil .nil) .nil)) (.node (some 446) (.node (some 240) (.node
  (some 362) .nil .nil) .nil) (.node (some 520) (.node (some 378) .nil .nil) .nil)))) (.node
  (some 235) (.node (some 491) (.node (some 1) (.node (some 426) (.node (some 507) .nil .nil)
  .nil) (.node (some 148) (.node (some 1) .nil .nil) .nil)) (.node (some 318) (.node (some 493)
  (.node (some 234) .nil .nil) .nil) (.node (some 392) (.node (some 250) .nil .nil) .nil)))
  (.node (some 343) (.node (some 443) (.node (some 237) (.node (some 382) .nil .nil) .nil)
  (.node (some 476) (.node (some 1) .nil .nil) .nil)) (.node (some 165) (.node (some 368) (.node
  (some 490) .nil .nil) .nil) (.node (some 251) (.node (some 506) .nil .nil) .nil)))))) (.node
  (some 264) (.node (some 328) (.node (some 456) (.node (some 331) (.node (some 439) (.node
  (some 266) (.node (some 347) .nil .nil) (.node (some 602) .nil .nil)) (.node (some 464) (.node
  (some 0) .nil .nil) .nil)) (.node (some 121) (.node (some 333) (.node (some 478) .nil .nil)
  .nil) (.node (some 1) (.node (some 90) .nil .nil) .nil))) (.node (some 35) (.node (some 283)
  (.node (some 522) (.node (some 152) .nil .nil) .nil) (.node (some 316) (.node (some 558) .nil
  .nil) .nil)) (.node (some 414) (.node (some 138) (.node (some 330) .nil .nil) .nil) (.node
  (some 488) (.node (some 346) .nil .nil) .nil)))) (.node (some 133) (.node (some 459) (.node
  (some 1) (.node (some 394) (.node (some 475) .nil .nil) .nil) (.node (some 40) (.node (some
  129) .nil .nil) .nil)) (.node (some 286) (.node (some 461) (.node (some 130) .nil .nil) .nil)
  (.node (some 360) (.node (some 218) .nil .nil) .nil))) (.node (some 311) (.node (some 411)
  (.node (some 141) (.node (some 350) .nil .nil) .nil) (.node (some 444) (.node (some 686) .nil
  .nil) .nil)) (.node (some 120) (.node (some 336) (.node (some 458) .nil .nil) .nil) (.node
  (some 1) (.node (some 474) .nil .nil) .nil))))) (.node (some 392) (.node (some 520) (.node
  (some 395) (.node (some 503) (.node (some 330) (.node (some 411) .nil .nil) (.node (some 666)
  .nil .nil)) (.node (some 539) (.node (some 65) .nil .nil) .nil)) (.node (some 152) (.node
  (some 397) (.node (some 120) .nil .nil) .nil) (.node (some 296) (.node (some 154) .nil .nil)
  .nil))) (.node (some 247) (.node (some 347) (.node (some 697) (.node (some 286) .nil .nil)
  .nil) (.node (some 380) (.node (some 622) .nil .nil) .nil)) (.node (some 478) (.node (some
  272) (.node (some 394) .nil .nil) .nil) (.node (some 0) (.node (some 410) .nil .nil) .nil))))
  (.node (some 267) (.node (some 523) (.node (some 154) (.node (some 458) (.node (some 121) .nil
  .nil) .nil) (.node (some 252) (.node (some 1) .nil .nil) .nil)) (.node (some 350) (.node (some
  524) (.node (some 266) .nil .nil) .nil) (.node (some 424) (.node (some 282) .nil .nil) .nil)))
  (.node (some 375) (.node (some 475) (.node (some 269) (.node (some 414) .nil .nil) .nil)
  (.node (some 508) (.node (some 26) .nil .nil) .nil)) (.node (some 130) (.node (some 400)
  (.node (some 522) .nil .nil) .nil) (.node (some 283) (.node (some 538) .nil .nil)
  .nil))))))))) (.node (some 1) (.node (some 116) (.node (some 110) (.node (some 147) (.node
  (some 276) (.node (some 404) (.node (some 279) (.node (some 387) (.node (some 142) (.node
  (some 295) .nil .nil) (.node (some 550) .nil .nil)) (.node (some 412) (.node (some 533) .nil
  .nil) .nil)) (.node (some 487) (.node (some 281) (.node (some 426) .nil .nil) .nil) (.node
  (some 520) (.node (some 38) .nil .nil) .nil))) (.node (some 1) (.node (some 1) (.node (some
  470) (.node (some 111) .nil .nil) .nil) (.node (some 264) (.node (some 1) .nil .nil) .nil))
  (.node (some 362) (.node (some 119) (.node (some 278) .nil .nil) .nil) (.node (some 436)
  (.node (some 294) .nil .nil) .nil)))) (.node (some 1) (.node (some 407) (.node (some 515)
  (.node (some 343) (.node (some 423) .nil .nil) (.node (some 678) .nil .nil)) (.node (some 118)
  (.node (some 77) .nil .nil) .nil)) (.node (some 234) (.node (some 409) (.node (some 110) .nil
  .nil) .nil) (.node (some 308) (.node (some 166) .nil .nil) .nil))) (.node (some 259) (.node
  (some 359) (.node (some 1) (.node (some 298) .nil .nil) .nil) (.node (some 392) (.node (some
  634) .nil .nil) .nil)) (.node (some 490) (.node (some 284) (.node (some 406) .nil .nil) .nil)
  (.node (some 1) (.node (some 422) .nil .nil) .nil))))) (.node (some 340) (.node (some 468)
  (.node (some 343) (.node (some 451) (.node (some 278) (.node (some 359) .nil .nil) (.node
  (some 615) .nil .nil)) (.node (some 476) (.node (some 39) .nil .nil) .nil)) (.node (some 111)
  (.node (some 345) (.node (some 490) .nil .nil) .nil) (.node (some 244) (.node (some 102) .nil
  .nil) .nil))) (.node (some 697) (.node (some 295) (.node (some 533) (.node (some 234) .nil
  .nil) .nil) (.node (some 328) (.node (some 570) .nil .nil) .nil)) (.node (some 426) (.node
  (some 150) (.node (some 343) .nil .nil) .nil) (.node (some 500) (.node (some 359) .nil .nil)
  .nil)))) (.node (some 145) (.node (some 471) (.node (some 119) (.node (some 406) (.node (some
  487) .nil .nil) .nil) (.node (some 1) (.node (some 141) .nil .nil) .nil)) (.node (some 298)
  (.node (some 473) (.node (some 142) .nil .nil) .nil) (.node (some 372) (.node (some 230) .nil
  .nil) .nil))) (.node (some 323) (.node (some 423) (.node (some 152) (.node (some 362) .nil
  .nil) .nil) (.node (some 456) (.node (some 0) .nil .nil) .nil)) (.node (some 110) (.node (some
  348) (.node (some 470) .nil .nil) .nil) (.node (some 1) (.node (some 486) .nil .nil)
  .nil)))))) (.node (some 244) (.node (some 308) (.node (some 436) (.node (some 311) (.node
  (some 419) (.node (some 246) (.node (some 327) .nil .nil) (.node (some 582) .nil .nil)) (.node
  (some 444) (.node (some 1) .nil .nil) .nil)) (.node (some 519) (.node (some 313) (.node (some
  458) .nil .nil) .nil) (.node (some 36) (.node (some 70) .nil .nil) .nil))) (.node (some 158)
  (.node (some 263) (.node (some 503) (.node (some 132) .nil .nil) .nil) (.node (some 296)
  (.node (some 0) .nil .nil) .nil)) (.node (some 394) (.node (some 165) (.node (some 310) .nil
  .nil) .nil) (.node (some 468) (.node (some 326) .nil .nil) .nil)))) (.node (some 160) (.node
  (some 439) (.node (some 1) (.node (some 374) (.node (some 455) .nil .nil) .nil) (.node (some
  163) (.node (some 42) .nil .nil) .nil)) (.node (some 266) (.node (some 441) (.node (some 34)
  .nil .nil) .nil) (.node (some 340) (.node (some 198) .nil .nil) .nil))) (.node (some 291)
  (.node (some 391) (.node (some 41) (.node (some 330) .nil .nil) .nil) (.node (some 424) (.node
  (some 666) .nil .nil) .nil)) (.node (some 522) (.node (some 316) (.node (some 438) .nil .nil)
  .nil) (.node (some 1) (.node (some 454) .nil .nil) .nil))))) (.node (some 372) (.node (some
  500) (.node (some 375) (.node (some 483) (.node (some 310) (.node (some 391) .nil .nil) (.node
  (some 646) .nil .nil)) (.node (some 508) (.node (some 1) .nil .nil) .nil)) (.node (some 132)
  (.node (some 377) (.node (some 522) .nil .nil) .nil) (.node (some 276) (.node (some 134) .nil
  .nil) .nil))) (.node (some 155) (.node (some 327) (.node (some 1) (.node (some 266) .nil .nil)
  .nil) (.node (some 360) (.node (some 602) .nil .nil) .nil)) (.node (some 458) (.node (some
  252) (.node (some 374) .nil .nil) .nil) (.node (some 1) (.node (some 390) .nil .nil) .nil))))
  (.node (some 247) (.node (some 503) (.node (some 134) (.node (some 438) (.node (some 519) .nil
  .nil) .nil) (.node (some 1) (.node (some 139) .nil .nil) .nil)) (.node (some 330) (.node (some
  505) (.node (some 246) .nil .nil) .nil) (.node (some 404) (.node (some 262) .nil .nil) .nil)))
  (.node (some 355) (.node (some 455) (.node (some 249) (.node (some 394) .nil .nil) .nil)
  (.node (some 488) (.node (some 6) .nil .nil) .nil)) (.node (some 34) (.node (some 380) (.node
  (some 503) .nil .nil) .nil) (.node (some 263) (.node (some 518) .nil .nil) .nil))))))) (.node
  (some 131) (.node (some 1) (.node (some 292) (.node (some 420) (.node (some 295) (.node (some
  403) (.node (some 0) (.node (some 311) .nil .nil) (.node (some 566) .nil .nil)) (.node (some
  428) (.node (some 33) .nil .nil) .nil)) (.node (some 503) (.node (some 297) (.node (some 442)
  .nil .nil) .nil) (.node (some 535) (.node (some 54) .nil .nil) .nil))) (.node (some 0) (.node
  (some 247) (.node (some 486) (.node (some 163) .nil .nil) .nil) (.node (some 280) (.node (some
  26) .nil .nil) .nil)) (.node (some 378) (.node (some 113) (.node (some 294) .nil .nil) .nil)
  (.node (some 452) (.node (some 310) .nil .nil) .nil)))) (.node (some 1) (.node (some 423)
  (.node (some 530) (.node (some 359) (.node (some 439) .nil .nil) (.node (some 694) .nil .nil))
  (.node (some 112) (.node (some 93) .nil .nil) .nil)) (.node (some 250) (.node (some 425)
  (.node (some 161) .nil .nil) .nil) (.node (some 324) (.node (some 182) .nil .nil) .nil)))
  (.node (some 275) (.node (some 375) (.node (some 1) (.node (some 314) .nil .nil) .nil) (.node
  (some 408) (.node (some 651) .nil .nil) .nil)) (.node (some 506) (.node (some 300) (.node
  (some 422) .nil .nil) .nil) (.node (some 0) (.node (some 438) .nil .nil) .nil))))) (.node
  (some 356) (.node (some 484) (.node (some 359) (.node (some 467) (.node (some 294) (.node
  (some 375) .nil .nil) (.node (some 630) .nil .nil)) (.node (some 492) (.node (some 34) .nil
  .nil) .nil)) (.node (some 163) (.node (some 361) (.node (some 506) .nil .nil) .nil) (.node
  (some 260) (.node (some 118) .nil .nil) .nil))) (.node (some 139) (.node (some 311) (.node
  (some 34) (.node (some 250) .nil .nil) .nil) (.node (some 344) (.node (some 586) .nil .nil)
  .nil)) (.node (some 442) (.node (some 236) (.node (some 359) .nil .nil) .nil) (.node (some
  516) (.node (some 374) .nil .nil) .nil)))) (.node (some 1) (.node (some 487) (.node (some 113)
  (.node (some 422) (.node (some 503) .nil .nil) .nil) (.node (some 144) (.node (some 697) .nil
  .nil) .nil)) (.node (some 314) (.node (some 489) (.node (some 0) .nil .nil) .nil) (.node (some
  388) (.node (some 246) .nil .nil) .nil))) (.node (some 339) (.node (some 439) (.node (some
  233) (.node (some 378) .nil .nil) .nil) (.node (some 472) (.node (some 45) .nil .nil) .nil))
  (.node (some 161) (.node (some 364) (.node (some 486) .nil .nil) .nil) (.node (some 247)
  (.node (some 503) .nil .nil) .nil)))))) (.node (some 260) (.node (some 324) (.node (some 452)
  (.node (some 327) (.node (some 435) (.node (some 262) (.node (some 343) .nil .nil) (.node
  (some 598) .nil .nil)) (.node (some 460) (.node (some 44) .nil .nil) .nil)) (.node (some 117)
  (.node (some 330) (.node (some 474) .nil .nil) .nil) (.node (some 1) (.node (some 86) .nil
  .nil) .nil))) (.node (some 1) (.node (some 279) (.node (some 518) (.node (some 148) .nil .nil)
  .nil) (.node (some 312) (.node (some 554) .nil .nil) .nil)) (.node (some 410) (.node (some
  134) (.node (some 326) .nil .nil) .nil) (.node (some 484) (.node (some 343) .nil .nil)
  .nil)))) (.node (some 129) (.node (some 455) (.node (some 697) (.node (some 390) (.node (some
  471) .nil .nil) .nil) (.node (some 36) (.node (some 114) .nil .nil) .nil)) (.node (some 282)
  (.node (some 457) (.node (some 1) .nil .nil) .nil) (.node (some 356) (.node (some 214) .nil
  .nil) .nil))) (.node (some 307) (.node (some 407) (.node (some 136) (.node (some 346) .nil
  .nil) .nil) (.node (some 440) (.node (some 682) .nil .nil) .nil)) (.node (some 116) (.node
  (some 332) (.node (some 454) .nil .nil) .nil) (.node (some 0) (.node (some 470) .nil .nil)
  .nil))))) (.node (some 388) (.node (some 516) (.node (some 391) (.node (some 499) (.node (some
  326) (.node (some 407) .nil .nil) (.node (some 662) .nil .nil)) (.node (some 524) (.node (some
  61) .nil .nil) .nil)) (.node (some 148) (.node (some 393) (.node (some 116) .nil .nil) .nil)
  (.node (some 292) (.node (some 150) .nil .nil) .nil))) (.node (some 243) (.node (some 343)
  (.node (some 124) (.node (some 282) .nil .nil) .nil) (.node (some 376) (.node (some 618) .nil
  .nil) .nil)) (.node (some 474) (.node (some 268) (.node (some 390) .nil .nil) .nil) (.node
  (some 44) (.node (some 406) .nil .nil) .nil)))) (.node (some 263) (.node (some 519) (.node
  (some 150) (.node (some 454) (.node (some 117) .nil .nil) .nil) (.node (some 248) (.node (some
  155) .nil .nil) .nil)) (.node (some 346) (.node (some 521) (.node (some 262) .nil .nil) .nil)
  (.node (some 420) (.node (some 278) .nil .nil) .nil))) (.node (some 371) (.node (some 471)
  (.node (some 265) (.node (some 410) .nil .nil) .nil) (.node (some 504) (.node (some 22) .nil
  .nil) .nil)) (.node (some 1) (.node (some 396) (.node (some 518) .nil .nil) .nil) (.node (some
  279) (.node (some 534) .nil .nil) .nil)))))))) (.node (some 124) (.node (some 1) (.node (some
  155) (.node (some 284) (.node (some 412) (.node (some 287) (.node (some 395) (.node (some 150)
  (.node (some 303) .nil .nil) (.node (some 558) .nil .nil)) (.node (some 420) (.node (some 697)
  .nil .nil) .nil)) (.node (some 495) (.node (some 289) (.node (some 434) .nil .nil) .nil)
  (.node (some 527) (.node (some 46) .nil .nil) .nil))) (.node (some 121) (.node (some 239)
  (.node (some 478) (.node (some 1) .nil .nil) .nil) (.node (some 272) (.node (some 1) .nil
  .nil) .nil)) (.node (some 370) (.node (some 127) (.node (some 286) .nil .nil) .nil) (.node
  (some 444) (.node (some 316) .nil .nil) .nil)))) (.node (some 122) (.node (some 415) (.node
  (some 523) (.node (some 350) (.node (some 431) .nil .nil) (.node (some 686) .nil .nil)) (.node
  (some 126) (.node (some 85) .nil .nil) .nil)) (.node (some 242) (.node (some 417) (.node (some
  1) .nil .nil) .nil) (.node (some 316) (.node (some 174) .nil .nil) .nil))) (.node (some 267)
  (.node (some 367) (.node (some 162) (.node (some 316) .nil .nil) .nil) (.node (some 400)
  (.node (some 642) .nil .nil) .nil)) (.node (some 498) (.node (some 292) (.node (some 414) .nil
  .nil) .nil) (.node (some 40) (.node (some 430) .nil .nil) .nil))))) (.node (some 348) (.node
  (some 476) (.node (some 351) (.node (some 459) (.node (some 286) (.node (some 367) .nil .nil)
  (.node (some 622) .nil .nil)) (.node (some 484) (.node (some 697) .nil .nil) .nil)) (.node
  (some 1) (.node (some 353) (.node (some 498) .nil .nil) .nil) (.node (some 252) (.node (some
  110) .nil .nil) .nil))) (.node (some 131) (.node (some 303) (.node (some 697) (.node (some
  242) .nil .nil) .nil) (.node (some 336) (.node (some 578) .nil .nil) .nil)) (.node (some 434)
  (.node (some 0) (.node (some 350) .nil .nil) .nil) (.node (some 508) (.node (some 366) .nil
  .nil) .nil)))) (.node (some 153) (.node (some 479) (.node (some 127) (.node (some 414) (.node
  (some 495) .nil .nil) .nil) (.node (some 136) (.node (some 149) .nil .nil) .nil)) (.node (some
  316) (.node (some 481) (.node (some 150) .nil .nil) .nil) (.node (some 380) (.node (some 238)
  .nil .nil) .nil))) (.node (some 331) (.node (some 431) (.node (some 1) (.node (some 370) .nil
  .nil) .nil) (.node (some 464) (.node (some 37) .nil .nil) .nil)) (.node (some 1) (.node (some
  356) (.node (some 478) .nil .nil) .nil) (.node (some 239) (.node (some 494) .nil .nil)
  .nil)))))) (.node (some 252) (.node (some 316) (.node (some 444) (.node (some 319) (.node
  (some 427) (.node (some 254) (.node (some 335) .nil .nil) (.node (some 590) .nil .nil)) (.node
  (some 452) (.node (some 36) .nil .nil) .nil)) (.node (some 538) (.node (some 321) (.node (some
  466) .nil .nil) .nil) (.node (some 44) (.node (some 78) .nil .nil) .nil))) (.node (some 166)
  (.node (some 271) (.node (some 510) (.node (some 141) .nil .nil) .nil) (.node (some 304)
  (.node (some 546) .nil .nil) .nil)) (.node (some 402) (.node (some 1) (.node (some 318) .nil
  .nil) .nil) (.node (some 476) (.node (some 334) .nil .nil) .nil)))) (.node (some 0) (.node
  (some 447) (.node (some 39) (.node (some 382) (.node (some 463) .nil .nil) .nil) (.node (some
  1) (.node (some 1) .nil .nil) .nil)) (.node (some 274) (.node (some 449) (.node (some 42) .nil
  .nil) .nil) (.node (some 348) (.node (some 206) .nil .nil) .nil))) (.node (some 299) (.node
  (some 399) (.node (some 1) (.node (some 338) .nil .nil) .nil) (.node (some 432) (.node (some
  674) .nil .nil) .nil)) (.node (some 697) (.node (some 324) (.node (some 446) .nil .nil) .nil)
  (.node (some 40) (.node (some 463) .nil .nil) .nil))))) (.node (some 380) (.node (some 508)
  (.node (some 383) (.node (some 491) (.node (some 318) (.node (some 399) .nil .nil) (.node
  (some 654) .nil .nil)) (.node (some 516) (.node (some 53) .nil .nil) .nil)) (.node (some 141)
  (.node (some 385) (.node (some 697) .nil .nil) .nil) (.node (some 284) (.node (some 142) .nil
  .nil) .nil))) (.node (some 235) (.node (some 335) (.node (some 116) (.node (some 274) .nil
  .nil) .nil) (.node (some 368) (.node (some 610) .nil .nil) .nil)) (.node (some 466) (.node
  (some 260) (.node (some 382) .nil .nil) .nil) (.node (some 36) (.node (some 398) .nil .nil)
  .nil)))) (.node (some 255) (.node (some 511) (.node (some 142) (.node (some 446) (.node (some
  538) .nil .nil) .nil) (.node (some 240) (.node (some 147) .nil .nil) .nil)) (.node (some 338)
  (.node (some 513) (.node (some 254) .nil .nil) .nil) (.node (some 412) (.node (some 270) .nil
  .nil) .nil))) (.node (some 364) (.node (some 463) (.node (some 257) (.node (some 402) .nil
  .nil) .nil) (.node (some 496) (.node (some 14) .nil .nil) .nil)) (.node (some 42) (.node (some
  388) (.node (some 510) .nil .nil) .nil) (.node (some 271) (.node (some 526) .nil .nil)
  .nil))))))) (.node (some 139) (.node (some 236) (.node (some 300) (.node (some 428) (.node
  (some 303) (.node (some 411) (.node (some 238) (.node (some 319) .nil .nil) (.node (some 574)
  .nil .nil)) (.node (some 436) (.node (some 41) .nil .nil) .nil)) (.node (some 511) (.node
  (some 305) (.node (some 450) .nil .nil) .nil) (.node (some 1) (.node (some 62) .nil .nil)
  .nil))) (.node (some 697) (.node (some 255) (.node (some 494) (.node (some 1) .nil .nil) .nil)
  (.node (some 288) (.node (some 1) .nil .nil) .nil)) (.node (some 386) (.node (some 1) (.node
  (some 316) .nil .nil) .nil) (.node (some 460) (.node (some 318) .nil .nil) .nil)))) (.node
  (some 0) (.node (some 431) (.node (some 538) (.node (some 366) (.node (some 447) .nil .nil)
  .nil) (.node (some 1) (.node (some 34) .nil .nil) .nil)) (.node (some 258) (.node (some 433)
  (.node (some 1) .nil .nil) .nil) (.node (some 332) (.node (some 190) .nil .nil) .nil))) (.node
  (some 283) (.node (some 383) (.node (some 33) (.node (some 322) .nil .nil) .nil) (.node (some
  416) (.node (some 658) .nil .nil) .nil)) (.node (some 514) (.node (some 308) (.node (some 430)
  .nil .nil) .nil) (.node (some 26) (.node (some 446) .nil .nil) .nil))))) (.node (some 364)
  (.node (some 492) (.node (some 367) (.node (some 475) (.node (some 316) (.node (some 383) .nil
  .nil) (.node (some 638) .nil .nil)) (.node (some 500) (.node (some 42) .nil .nil) .nil))
  (.node (some 1) (.node (some 369) (.node (some 514) .nil .nil) .nil) (.node (some 268) (.node
  (some 126) .nil .nil) .nil))) (.node (some 147) (.node (some 319) (.node (some 42) (.node
  (some 258) .nil .nil) .nil) (.node (some 352) (.node (some 594) .nil .nil) .nil)) (.node (some
  450) (.node (some 244) (.node (some 366) .nil .nil) .nil) (.node (some 524) (.node (some 382)
  .nil .nil) .nil)))) (.node (some 239) (.node (some 495) (.node (some 1) (.node (some 430)
  (.node (some 511) .nil .nil) .nil) (.node (some 152) (.node (some 131) .nil .nil) .nil))
  (.node (some 322) (.node (some 497) (.node (some 238) .nil .nil) .nil) (.node (some 396)
  (.node (some 254) .nil .nil) .nil))) (.node (some 347) (.node (some 447) (.node (some 241)
  (.node (some 386) .nil .nil) .nil) (.node (some 480) (.node (some 1) .nil .nil) .nil)) (.node
  (some 1) (.node (some 372) (.node (some 494) .nil .nil) .nil) (.node (some 255) (.node (some
  510) .nil .nil) .nil)))))) (.node (some 268) (.node (some 332) (.node (some 460) (.node (some
  335) (.node (some 443) (.node (some 270) (.node (some 351) .nil .nil) (.node (some 606) .nil
  .nil)) (.node (some 468) (.node (some 1) .nil .nil) .nil)) (.node (some 125) (.node (some 337)
  (.node (some 482) .nil .nil) .nil) (.node (some 236) (.node (some 94) .nil .nil) .nil)))
  (.node (some 39) (.node (some 287) (.node (some 525) (.node (some 156) .nil .nil) .nil) (.node
  (some 320) (.node (some 562) .nil .nil) .nil)) (.node (some 418) (.node (some 142) (.node
  (some 334) .nil .nil) .nil) (.node (some 492) (.node (some 350) .nil .nil) .nil)))) (.node
  (some 137) (.node (some 463) (.node (some 1) (.node (some 398) (.node (some 479) .nil .nil)
  .nil) (.node (some 44) (.node (some 133) .nil .nil) .nil)) (.node (some 290) (.node (some 465)
  (.node (some 134) .nil .nil) .nil) (.node (some 364) (.node (some 222) .nil .nil) .nil)))
  (.node (some 315) (.node (some 415) (.node (some 144) (.node (some 354) .nil .nil) .nil)
  (.node (some 448) (.node (some 690) .nil .nil) .nil)) (.node (some 124) (.node (some 340)
  (.node (some 463) .nil .nil) .nil) (.node (some 1) (.node (some 478) .nil .nil) .nil)))))
  (.node (some 396) (.node (some 524) (.node (some 399) (.node (some 507) (.node (some 334)
  (.node (some 415) .nil .nil) (.node (some 670) .nil .nil)) (.node (some 1) (.node (some 69)
  .nil .nil) .nil)) (.node (some 156) (.node (some 401) (.node (some 124) .nil .nil) .nil)
  (.node (some 300) (.node (some 158) .nil .nil) .nil))) (.node (some 251) (.node (some 351)
  (.node (some 110) (.node (some 290) .nil .nil) .nil) (.node (some 384) (.node (some 626) .nil
  .nil) .nil)) (.node (some 482) (.node (some 276) (.node (some 398) .nil .nil) .nil) (.node
  (some 13) (.node (some 414) .nil .nil) .nil)))) (.node (some 271) (.node (some 538) (.node
  (some 0) (.node (some 463) (.node (some 125) .nil .nil) .nil) (.node (some 256) (.node (some
  1) .nil .nil) .nil)) (.node (some 354) (.node (some 540) (.node (some 270) .nil .nil) .nil)
  (.node (some 428) (.node (some 286) .nil .nil) .nil))) (.node (some 379) (.node (some 479)
  (.node (some 273) (.node (some 418) .nil .nil) .nil) (.node (some 512) (.node (some 30) .nil
  .nil) .nil)) (.node (some 134) (.node (some 404) (.node (some 525) .nil .nil) .nil) (.node
  (some 287) (.node (some 542) .nil .nil) .nil)))))))))) (.node (some 1) (.node (some 1) (.node
  (some 1) (.node (some 1) (.node (some 145) (.node (some 274) (.node (some 402) (.node (some
  277) (.node (some 385) (.node (some 141) (.node (some 293) .nil .nil) (.node (some 548) .nil
  .nil)) (.node (some 410) (.node (some 531) .nil .nil) .nil)) (.node (some 485) (.node (some
  279) (.node (some 424) .nil .nil) .nil) (.node (some 518) (.node (some 36) .nil .nil) .nil)))
  (.node (some 1) (.node (some 1) (.node (some 468) (.node (some 109) .nil .nil) .nil) (.node
  (some 262) (.node (some 1) .nil .nil) .nil)) (.node (some 360) (.node (some 117) (.node (some
  276) .nil .nil) .nil) (.node (some 434) (.node (some 292) .nil .nil) .nil)))) (.node (some
  697) (.node (some 406) (.node (some 513) (.node (some 340) (.node (some 421) .nil .nil) (.node
  (some 676) .nil .nil)) (.node (some 116) (.node (some 75) .nil .nil) .nil)) (.node (some 1)
  (.node (some 407) (.node (some 1) .nil .nil) .nil) (.node (some 316) (.node (some 164) .nil
  .nil) .nil))) (.node (some 257) (.node (some 357) (.node (some 0) (.node (some 296) .nil .nil)
  .nil) (.node (some 390) (.node (some 632) .nil .nil) .nil)) (.node (some 488) (.node (some
  282) (.node (some 404) .nil .nil) .nil) (.node (some 697) (.node (some 420) .nil .nil)
  .nil))))) (.node (some 338) (.node (some 466) (.node (some 341) (.node (some 449) (.node (some
  276) (.node (some 357) .nil .nil) (.node (some 612) .nil .nil)) (.node (some 474) (.node (some
  37) .nil .nil) .nil)) (.node (some 109) (.node (some 343) (.node (some 488) .nil .nil) .nil)
  (.node (some 242) (.node (some 100) .nil .nil) .nil))) (.node (some 45) (.node (some 293)
  (.node (some 531) (.node (some 1) .nil .nil) .nil) (.node (some 326) (.node (some 568) .nil
  .nil) .nil)) (.node (some 424) (.node (some 148) (.node (some 340) .nil .nil) .nil) (.node
  (some 498) (.node (some 356) .nil .nil) .nil)))) (.node (some 143) (.node (some 469) (.node
  (some 117) (.node (some 404) (.node (some 485) .nil .nil) .nil) (.node (some 1) (.node (some
  139) .nil .nil) .nil)) (.node (some 296) (.node (some 471) (.node (some 141) .nil .nil) .nil)
  (.node (some 370) (.node (some 228) .nil .nil) .nil))) (.node (some 321) (.node (some 421)
  (.node (some 150) (.node (some 360) .nil .nil) .nil) (.node (some 454) (.node (some 696) .nil
  .nil) .nil)) (.node (some 1) (.node (some 346) (.node (some 468) .nil .nil) .nil) (.node (some
  1) (.node (some 484) .nil .nil) .nil)))))) (.node (some 242) (.node (some 316) (.node (some
  434) (.node (some 309) (.node (some 417) (.node (some 244) (.node (some 325) .nil .nil) (.node
  (some 580) .nil .nil)) (.node (some 442) (.node (some 697) .nil .nil) .nil)) (.node (some 517)
  (.node (some 311) (.node (some 456) .nil .nil) .nil) (.node (some 34) (.node (some 68) .nil
  .nil) .nil))) (.node (some 1) (.node (some 261) (.node (some 500) (.node (some 130) .nil .nil)
  .nil) (.node (some 294) (.node (some 18) .nil .nil) .nil)) (.node (some 392) (.node (some 163)
  (.node (some 308) .nil .nil) .nil) (.node (some 466) (.node (some 324) .nil .nil) .nil))))
  (.node (some 158) (.node (some 438) (.node (some 1) (.node (some 372) (.node (some 453) .nil
  .nil) .nil) (.node (some 161) (.node (some 40) .nil .nil) .nil)) (.node (some 264) (.node
  (some 439) (.node (some 1) .nil .nil) .nil) (.node (some 338) (.node (some 196) .nil .nil)
  .nil))) (.node (some 289) (.node (some 389) (.node (some 39) (.node (some 328) .nil .nil)
  .nil) (.node (some 422) (.node (some 665) .nil .nil) .nil)) (.node (some 520) (.node (some
  314) (.node (some 436) .nil .nil) .nil) (.node (some 697) (.node (some 452) .nil .nil)
  .nil))))) (.node (some 370) (.node (some 498) (.node (some 373) (.node (some 481) (.node (some
  308) (.node (some 389) .nil .nil) (.node (some 644) .nil .nil)) (.node (some 506) (.node (some
  0) .nil .nil) .nil)) (.node (some 130) (.node (some 375) (.node (some 520) .nil .nil) .nil)
  (.node (some 274) (.node (some 132) .nil .nil) .nil))) (.node (some 153) (.node (some 325)
  (.node (some 0) (.node (some 264) .nil .nil) .nil) (.node (some 359) (.node (some 600) .nil
  .nil) .nil)) (.node (some 456) (.node (some 250) (.node (some 372) .nil .nil) .nil) (.node
  (some 697) (.node (some 388) .nil .nil) .nil)))) (.node (some 245) (.node (some 501) (.node
  (some 132) (.node (some 436) (.node (some 517) .nil .nil) .nil) (.node (some 0) (.node (some
  137) .nil .nil) .nil)) (.node (some 328) (.node (some 503) (.node (some 244) .nil .nil) .nil)
  (.node (some 402) (.node (some 260) .nil .nil) .nil))) (.node (some 353) (.node (some 453)
  (.node (some 247) (.node (some 392) .nil .nil) .nil) (.node (some 486) (.node (some 4) .nil
  .nil) .nil)) (.node (some 1) (.node (some 378) (.node (some 500) .nil .nil) .nil) (.node (some
  261) (.node (some 516) .nil .nil) .nil))))))) (.node (some 129) (.node (some 1) (.node (some
  290) (.node (some 418) (.node (some 293) (.node (some 401) (.node (some 156) (.node (some 309)
  .nil .nil) (.node (some 564) .nil .nil)) (.node (some 426) (.node (some 1) .nil .nil) .nil))
  (.node (some 501) (.node (some 295) (.node (some 440) .nil .nil) .nil) (.node (some 533)
  (.node (some 52) .nil .nil) .nil))) (.node (some 127) (.node (some 245) (.node (some 484)
  (.node (some 161) .nil .nil) .nil) (.node (some 278) (.node (some 24) .nil .nil) .nil)) (.node
  (some 376) (.node (some 111) (.node (some 292) .nil .nil) .nil) (.node (some 450) (.node (some
  308) .nil .nil) .nil)))) (.node (some 697) (.node (some 421) (.node (some 528) (.node (some
  356) (.node (some 438) .nil .nil) (.node (some 692) .nil .nil)) (.node (some 110) (.node (some
  91) .nil .nil) .nil)) (.node (some 248) (.node (some 423) (.node (some 159) .nil .nil) .nil)
  (.node (some 322) (.node (some 180) .nil .nil) .nil))) (.node (some 273) (.node (some 373)
  (.node (some 0) (.node (some 312) .nil .nil) .nil) (.node (some 406) (.node (some 648) .nil
  .nil) .nil)) (.node (some 504) (.node (some 298) (.node (some 420) .nil .nil) .nil) (.node
  (some 46) (.node (some 436) .nil .nil) .nil))))) (.node (some 354) (.node (some 482) (.node
  (some 357) (.node (some 465) (.node (some 292) (.node (some 373) .nil .nil) (.node (some 628)
  .nil .nil)) (.node (some 490) (.node (some 1) .nil .nil) .nil)) (.node (some 161) (.node (some
  359) (.node (some 504) .nil .nil) .nil) (.node (some 258) (.node (some 116) .nil .nil) .nil)))
  (.node (some 137) (.node (some 309) (.node (some 1) (.node (some 248) .nil .nil) .nil) (.node
  (some 343) (.node (some 584) .nil .nil) .nil)) (.node (some 440) (.node (some 234) (.node
  (some 356) .nil .nil) .nil) (.node (some 514) (.node (some 372) .nil .nil) .nil)))) (.node
  (some 1) (.node (some 485) (.node (some 111) (.node (some 420) (.node (some 501) .nil .nil)
  .nil) (.node (some 142) (.node (some 155) .nil .nil) .nil)) (.node (some 312) (.node (some
  487) (.node (some 156) .nil .nil) .nil) (.node (some 386) (.node (some 244) .nil .nil) .nil)))
  (.node (some 337) (.node (some 438) (.node (some 1) (.node (some 376) .nil .nil) .nil) (.node
  (some 470) (.node (some 43) .nil .nil) .nil)) (.node (some 159) (.node (some 362) (.node (some
  484) .nil .nil) .nil) (.node (some 245) (.node (some 500) .nil .nil) .nil)))))) (.node (some
  258) (.node (some 322) (.node (some 450) (.node (some 325) (.node (some 433) (.node (some 260)
  (.node (some 341) .nil .nil) (.node (some 596) .nil .nil)) (.node (some 458) (.node (some 42)
  .nil .nil) .nil)) (.node (some 1) (.node (some 327) (.node (some 472) .nil .nil) .nil) (.node
  (some 1) (.node (some 84) .nil .nil) .nil))) (.node (some 1) (.node (some 277) (.node (some
  516) (.node (some 146) .nil .nil) .nil) (.node (some 310) (.node (some 552) .nil .nil) .nil))
  (.node (some 408) (.node (some 132) (.node (some 324) .nil .nil) .nil) (.node (some 482)
  (.node (some 340) .nil .nil) .nil)))) (.node (some 1) (.node (some 453) (.node (some 45)
  (.node (some 388) (.node (some 469) .nil .nil) .nil) (.node (some 34) (.node (some 112) .nil
  .nil) .nil)) (.node (some 280) (.node (some 455) (.node (some 0) .nil .nil) .nil) (.node (some
  354) (.node (some 212) .nil .nil) .nil))) (.node (some 305) (.node (some 406) (.node (some
  134) (.node (some 344) .nil .nil) .nil) (.node (some 438) (.node (some 680) .nil .nil) .nil))
  (.node (some 1) (.node (some 330) (.node (some 452) .nil .nil) .nil) (.node (some 46) (.node
  (some 468) .nil .nil) .nil))))) (.node (some 386) (.node (some 514) (.node (some 389) (.node
  (some 497) (.node (some 324) (.node (some 406) .nil .nil) (.node (some 660) .nil .nil)) (.node
  (some 522) (.node (some 59) .nil .nil) .nil)) (.node (some 146) (.node (some 391) (.node (some
  1) .nil .nil) .nil) (.node (some 290) (.node (some 148) .nil .nil) .nil))) (.node (some 241)
  (.node (some 341) (.node (some 122) (.node (some 280) .nil .nil) .nil) (.node (some 374)
  (.node (some 616) .nil .nil) .nil)) (.node (some 472) (.node (some 266) (.node (some 388) .nil
  .nil) .nil) (.node (some 42) (.node (some 404) .nil .nil) .nil)))) (.node (some 261) (.node
  (some 517) (.node (some 148) (.node (some 452) (.node (some 1) .nil .nil) .nil) (.node (some
  246) (.node (some 153) .nil .nil) .nil)) (.node (some 344) (.node (some 519) (.node (some 260)
  .nil .nil) .nil) (.node (some 418) (.node (some 276) .nil .nil) .nil))) (.node (some 369)
  (.node (some 469) (.node (some 263) (.node (some 408) .nil .nil) .nil) (.node (some 503)
  (.node (some 20) .nil .nil) .nil)) (.node (some 0) (.node (some 394) (.node (some 516) .nil
  .nil) .nil) (.node (some 277) (.node (some 532) .nil .nil) .nil)))))))) (.node (some 122)
  (.node (some 0) (.node (some 153) (.node (some 282) (.node (some 410) (.node (some 285) (.node
  (some 393) (.node (some 148) (.node (some 301) .nil .nil) (.node (some 556) .nil .nil)) (.node
  (some 418) (.node (some 539) .nil .nil) .nil)) (.node (some 493) (.node (some 287) (.node
  (some 432) .nil .nil) .nil) (.node (some 525) (.node (some 44) .nil .nil) .nil))) (.node (some
  119) (.node (some 237) (.node (some 476) (.node (some 1) .nil .nil) .nil) (.node (some 270)
  (.node (some 1) .nil .nil) .nil)) (.node (some 368) (.node (some 125) (.node (some 284) .nil
  .nil) .nil) (.node (some 442) (.node (some 300) .nil .nil) .nil)))) (.node (some 120) (.node
  (some 413) (.node (some 521) (.node (some 348) (.node (some 429) .nil .nil) (.node (some 684)
  .nil .nil)) (.node (some 124) (.node (some 83) .nil .nil) .nil)) (.node (some 240) (.node
  (some 415) (.node (some 0) .nil .nil) .nil) (.node (some 314) (.node (some 172) .nil .nil)
  .nil))) (.node (some 265) (.node (some 365) (.node (some 160) (.node (some 304) .nil .nil)
  .nil) (.node (some 398) (.node (some 640) .nil .nil) .nil)) (.node (some 496) (.node (some
  290) (.node (some 412) .nil .nil) .nil) (.node (some 38) (.node (some 428) .nil .nil)
  .nil))))) (.node (some 346) (.node (some 474) (.node (some 349) (.node (some 457) (.node (some
  284) (.node (some 365) .nil .nil) (.node (some 620) .nil .nil)) (.node (some 482) (.node (some
  45) .nil .nil) .nil)) (.node (some 1) (.node (some 351) (.node (some 496) .nil .nil) .nil)
  (.node (some 250) (.node (some 108) .nil .nil) .nil))) (.node (some 129) (.node (some 301)
  (.node (some 539) (.node (some 240) .nil .nil) .nil) (.node (some 334) (.node (some 576) .nil
  .nil) .nil)) (.node (some 432) (.node (some 156) (.node (some 348) .nil .nil) .nil) (.node
  (some 506) (.node (some 364) .nil .nil) .nil)))) (.node (some 151) (.node (some 477) (.node
  (some 125) (.node (some 412) (.node (some 493) .nil .nil) .nil) (.node (some 134) (.node (some
  147) .nil .nil) .nil)) (.node (some 304) (.node (some 479) (.node (some 148) .nil .nil) .nil)
  (.node (some 378) (.node (some 236) .nil .nil) .nil))) (.node (some 330) (.node (some 429)
  (.node (some 0) (.node (some 368) .nil .nil) .nil) (.node (some 463) (.node (some 35) .nil
  .nil) .nil)) (.node (some 0) (.node (some 354) (.node (some 476) .nil .nil) .nil) (.node (some
  237) (.node (some 492) .nil .nil) .nil)))))) (.node (some 250) (.node (some 314) (.node (some
  442) (.node (some 317) (.node (some 425) (.node (some 252) (.node (some 333) .nil .nil) (.node
  (some 588) .nil .nil)) (.node (some 450) (.node (some 34) .nil .nil) .nil)) (.node (some 524)
  (.node (some 319) (.node (some 464) .nil .nil) .nil) (.node (some 42) (.node (some 76) .nil
  .nil) .nil))) (.node (some 164) (.node (some 269) (.node (some 508) (.node (some 138) .nil
  .nil) .nil) (.node (some 316) (.node (some 544) .nil .nil) .nil)) (.node (some 400) (.node
  (some 1) (.node (some 316) .nil .nil) .nil) (.node (some 474) (.node (some 332) .nil .nil)
  .nil)))) (.node (some 166) (.node (some 445) (.node (some 37) (.node (some 380) (.node (some
  461) .nil .nil) .nil) (.node (some 1) (.node (some 0) .nil .nil) .nil)) (.node (some 272)
  (.node (some 447) (.node (some 40) .nil .nil) .nil) (.node (some 346) (.node (some 204) .nil
  .nil) .nil))) (.node (some 297) (.node (some 397) (.node (some 697) (.node (some 336) .nil
  .nil) .nil) (.node (some 430) (.node (some 672) .nil .nil) .nil)) (.node (some 539) (.node
  (some 322) (.node (some 444) .nil .nil) .nil) (.node (some 38) (.node (some 460) .nil .nil)
  .nil))))) (.node (some 378) (.node (some 506) (.node (some 381) (.node (some 489) (.node (some
  316) (.node (some 397) .nil .nil) (.node (some 652) .nil .nil)) (.node (some 514) (.node (some
  51) .nil .nil) .nil)) (.node (some 138) (.node (some 383) (.node (some 539) .nil .nil) .nil)
  (.node (some 282) (.node (some 141) .nil .nil) .nil))) (.node (some 233) (.node (some 333)
  (.node (some 1) (.node (some 272) .nil .nil) .nil) (.node (some 366) (.node (some 608) .nil
  .nil) .nil)) (.node (some 464) (.node (some 258) (.node (some 380) .nil .nil) .nil) (.node
  (some 34) (.node (some 396) .nil .nil) .nil)))) (.node (some 253) (.node (some 509) (.node
  (some 141) (.node (some 444) (.node (some 524) .nil .nil) .nil) (.node (some 238) (.node (some
  145) .nil .nil) .nil)) (.node (some 336) (.node (some 511) (.node (some 252) .nil .nil) .nil)
  (.node (some 410) (.node (some 268) .nil .nil) .nil))) (.node (some 361) (.node (some 461)
  (.node (some 255) (.node (some 400) .nil .nil) .nil) (.node (some 494) (.node (some 12) .nil
  .nil) .nil)) (.node (some 40) (.node (some 386) (.node (some 508) .nil .nil) .nil) (.node
  (some 269) (.node (some 524) .nil .nil) .nil))))))) (.node (some 137) (.node (some 234) (.node
  (some 298) (.node (some 426) (.node (some 301) (.node (some 409) (.node (some 236) (.node
  (some 317) .nil .nil) (.node (some 573) .nil .nil)) (.node (some 434) (.node (some 39) .nil
  .nil) .nil)) (.node (some 509) (.node (some 303) (.node (some 448) .nil .nil) .nil) (.node
  (some 697) (.node (some 61) .nil .nil) .nil))) (.node (some 113) (.node (some 253) (.node
  (some 492) (.node (some 1) .nil .nil) .nil) (.node (some 286) (.node (some 697) .nil .nil)
  .nil)) (.node (some 384) (.node (some 1) (.node (some 300) .nil .nil) .nil) (.node (some 458)
  (.node (some 316) .nil .nil) .nil)))) (.node (some 114) (.node (some 429) (.node (some 536)
  (.node (some 364) (.node (some 445) .nil .nil) .nil) (.node (some 1) (.node (some 1) .nil
  .nil) .nil)) (.node (some 256) (.node (some 431) (.node (some 697) .nil .nil) .nil) (.node
  (some 330) (.node (some 188) .nil .nil) .nil))) (.node (some 281) (.node (some 381) (.node
  (some 1) (.node (some 320) .nil .nil) .nil) (.node (some 414) (.node (some 656) .nil .nil)
  .nil)) (.node (some 512) (.node (some 316) (.node (some 428) .nil .nil) .nil) (.node (some 24)
  (.node (some 444) .nil .nil) .nil))))) (.node (some 362) (.node (some 490) (.node (some 365)
  (.node (some 473) (.node (some 300) (.node (some 381) .nil .nil) (.node (some 636) .nil .nil))
  (.node (some 498) (.node (some 40) .nil .nil) .nil)) (.node (some 1) (.node (some 367) (.node
  (some 512) .nil .nil) .nil) (.node (some 266) (.node (some 124) .nil .nil) .nil))) (.node
  (some 145) (.node (some 317) (.node (some 40) (.node (some 256) .nil .nil) .nil) (.node (some
  350) (.node (some 592) .nil .nil) .nil)) (.node (some 448) (.node (some 242) (.node (some 364)
  .nil .nil) .nil) (.node (some 522) (.node (some 380) .nil .nil) .nil)))) (.node (some 237)
  (.node (some 493) (.node (some 1) (.node (some 428) (.node (some 509) .nil .nil) .nil) (.node
  (some 150) (.node (some 129) .nil .nil) .nil)) (.node (some 320) (.node (some 495) (.node
  (some 236) .nil .nil) .nil) (.node (some 394) (.node (some 252) .nil .nil) .nil))) (.node
  (some 345) (.node (some 445) (.node (some 239) (.node (some 384) .nil .nil) .nil) (.node (some
  478) (.node (some 1) .nil .nil) .nil)) (.node (some 697) (.node (some 370) (.node (some 492)
  .nil .nil) .nil) (.node (some 253) (.node (some 508) .nil .nil) .nil)))))) (.node (some 266)
  (.node (some 330) (.node (some 458) (.node (some 333) (.node (some 441) (.node (some 268)
  (.node (some 349) .nil .nil) (.node (some 604) .nil .nil)) (.node (some 466) (.node (some 1)
  .nil .nil) .nil)) (.node (some 123) (.node (some 335) (.node (some 480) .nil .nil) .nil)
  (.node (some 234) (.node (some 92) .nil .nil) .nil))) (.node (some 37) (.node (some 285)
  (.node (some 524) (.node (some 154) .nil .nil) .nil) (.node (some 318) (.node (some 560) .nil
  .nil) .nil)) (.node (some 416) (.node (some 141) (.node (some 332) .nil .nil) .nil) (.node
  (some 490) (.node (some 348) .nil .nil) .nil)))) (.node (some 135) (.node (some 461) (.node
  (some 1) (.node (some 396) (.node (some 477) .nil .nil) .nil) (.node (some 42) (.node (some
  131) .nil .nil) .nil)) (.node (some 288) (.node (some 463) (.node (some 132) .nil .nil) .nil)
  (.node (some 362) (.node (some 220) .nil .nil) .nil))) (.node (some 313) (.node (some 413)
  (.node (some 142) (.node (some 352) .nil .nil) .nil) (.node (some 446) (.node (some 688) .nil
  .nil) .nil)) (.node (some 122) (.node (some 338) (.node (some 460) .nil .nil) .nil) (.node
  (some 1) (.node (some 476) .nil .nil) .nil))))) (.node (some 394) (.node (some 522) (.node
  (some 397) (.node (some 505) (.node (some 332) (.node (some 413) .nil .nil) (.node (some 668)
  .nil .nil)) (.node (some 697) (.node (some 67) .nil .nil) .nil)) (.node (some 154) (.node
  (some 399) (.node (some 122) .nil .nil) .nil) (.node (some 298) (.node (some 156) .nil .nil)
  .nil))) (.node (some 249) (.node (some 349) (.node (some 1) (.node (some 288) .nil .nil) .nil)
  (.node (some 382) (.node (some 624) .nil .nil) .nil)) (.node (some 480) (.node (some 274)
  (.node (some 396) .nil .nil) .nil) (.node (some 1) (.node (some 412) .nil .nil) .nil))))
  (.node (some 269) (.node (some 524) (.node (some 156) (.node (some 460) (.node (some 123) .nil
  .nil) .nil) (.node (some 254) (.node (some 1) .nil .nil) .nil)) (.node (some 352) (.node (some
  538) (.node (some 268) .nil .nil) .nil) (.node (some 426) (.node (some 284) .nil .nil) .nil)))
  (.node (some 377) (.node (some 477) (.node (some 271) (.node (some 416) .nil .nil) .nil)
  (.node (some 510) (.node (some 28) .nil .nil) .nil)) (.node (some 132) (.node (some 402)
  (.node (some 524) .nil .nil) .nil) (.node (some 285) (.node (some 540) .nil .nil)
  .nil))))))))) (.node (some 1) (.node (some 118) (.node (some 112) (.node (some 149) (.node
  (some 278) (.node (some 406) (.node (some 281) (.node (some 389) (.node (some 144) (.node
  (some 297) .nil .nil) (.node (some 552) .nil .nil)) (.node (some 414) (.node (some 535) .nil
  .nil) .nil)) (.node (some 489) (.node (some 283) (.node (some 428) .nil .nil) .nil) (.node
  (some 522) (.node (some 40) .nil .nil) .nil))) (.node (some 1) (.node (some 233) (.node (some
  472) (.node (some 113) .nil .nil) .nil) (.node (some 266) (.node (some 1) .nil .nil) .nil))
  (.node (some 364) (.node (some 121) (.node (some 280) .nil .nil) .nil) (.node (some 438)
  (.node (some 296) .nil .nil) .nil)))) (.node (some 116) (.node (some 409) (.node (some 517)
  (.node (some 344) (.node (some 425) .nil .nil) (.node (some 680) .nil .nil)) (.node (some 120)
  (.node (some 79) .nil .nil) .nil)) (.node (some 236) (.node (some 411) (.node (some 112) .nil
  .nil) .nil) (.node (some 310) (.node (some 168) .nil .nil) .nil))) (.node (some 261) (.node
  (some 361) (.node (some 1) (.node (some 300) .nil .nil) .nil) (.node (some 394) (.node (some
  636) .nil .nil) .nil)) (.node (some 492) (.node (some 286) (.node (some 408) .nil .nil) .nil)
  (.node (some 34) (.node (some 424) .nil .nil) .nil))))) (.node (some 343) (.node (some 470)
  (.node (some 345) (.node (some 453) (.node (some 280) (.node (some 361) .nil .nil) (.node
  (some 616) .nil .nil)) (.node (some 478) (.node (some 41) .nil .nil) .nil)) (.node (some 113)
  (.node (some 347) (.node (some 492) .nil .nil) .nil) (.node (some 246) (.node (some 104) .nil
  .nil) .nil))) (.node (some 1) (.node (some 297) (.node (some 535) (.node (some 236) .nil .nil)
  .nil) (.node (some 330) (.node (some 573) .nil .nil) .nil)) (.node (some 428) (.node (some
  152) (.node (some 344) .nil .nil) .nil) (.node (some 503) (.node (some 360) .nil .nil)
  .nil)))) (.node (some 147) (.node (some 473) (.node (some 121) (.node (some 408) (.node (some
  489) .nil .nil) .nil) (.node (some 130) (.node (some 143) .nil .nil) .nil)) (.node (some 300)
  (.node (some 475) (.node (some 144) .nil .nil) .nil) (.node (some 374) (.node (some 232) .nil
  .nil) .nil))) (.node (some 325) (.node (some 425) (.node (some 154) (.node (some 364) .nil
  .nil) .nil) (.node (some 458) (.node (some 1) .nil .nil) .nil)) (.node (some 112) (.node (some
  350) (.node (some 472) .nil .nil) .nil) (.node (some 233) (.node (some 488) .nil .nil)
  .nil)))))) (.node (some 246) (.node (some 310) (.node (some 438) (.node (some 313) (.node
  (some 421) (.node (some 248) (.node (some 330) .nil .nil) (.node (some 584) .nil .nil)) (.node
  (some 446) (.node (some 1) .nil .nil) .nil)) (.node (some 521) (.node (some 315) (.node (some
  460) .nil .nil) .nil) (.node (some 38) (.node (some 72) .nil .nil) .nil))) (.node (some 160)
  (.node (some 265) (.node (some 504) (.node (some 134) .nil .nil) .nil) (.node (some 298)
  (.node (some 1) .nil .nil) .nil)) (.node (some 396) (.node (some 697) (.node (some 312) .nil
  .nil) .nil) (.node (some 470) (.node (some 328) .nil .nil) .nil)))) (.node (some 162) (.node
  (some 441) (.node (some 33) (.node (some 376) (.node (some 457) .nil .nil) .nil) (.node (some
  165) (.node (some 44) .nil .nil) .nil)) (.node (some 268) (.node (some 443) (.node (some 36)
  .nil .nil) .nil) (.node (some 343) (.node (some 200) .nil .nil) .nil))) (.node (some 293)
  (.node (some 393) (.node (some 43) (.node (some 332) .nil .nil) .nil) (.node (some 426) (.node
  (some 668) .nil .nil) .nil)) (.node (some 524) (.node (some 318) (.node (some 440) .nil .nil)
  .nil) (.node (some 34) (.node (some 456) .nil .nil) .nil))))) (.node (some 374) (.node (some
  503) (.node (some 377) (.node (some 485) (.node (some 312) (.node (some 393) .nil .nil) (.node
  (some 648) .nil .nil)) (.node (some 510) (.node (some 1) .nil .nil) .nil)) (.node (some 134)
  (.node (some 379) (.node (some 524) .nil .nil) .nil) (.node (some 278) (.node (some 136) .nil
  .nil) .nil))) (.node (some 697) (.node (some 330) (.node (some 1) (.node (some 268) .nil .nil)
  .nil) (.node (some 362) (.node (some 604) .nil .nil) .nil)) (.node (some 460) (.node (some
  254) (.node (some 376) .nil .nil) .nil) (.node (some 1) (.node (some 392) .nil .nil) .nil))))
  (.node (some 249) (.node (some 505) (.node (some 136) (.node (some 440) (.node (some 521) .nil
  .nil) .nil) (.node (some 234) (.node (some 141) .nil .nil) .nil)) (.node (some 332) (.node
  (some 507) (.node (some 248) .nil .nil) .nil) (.node (some 406) (.node (some 264) .nil .nil)
  .nil))) (.node (some 357) (.node (some 457) (.node (some 251) (.node (some 396) .nil .nil)
  .nil) (.node (some 490) (.node (some 8) .nil .nil) .nil)) (.node (some 36) (.node (some 382)
  (.node (some 504) .nil .nil) .nil) (.node (some 265) (.node (some 520) .nil .nil) .nil)))))))
  (.node (some 133) (.node (some 1) (.node (some 294) (.node (some 422) (.node (some 297) (.node
  (some 406) (.node (some 1) (.node (some 313) .nil .nil) (.node (some 568) .nil .nil)) (.node
  (some 430) (.node (some 35) .nil .nil) .nil)) (.node (some 505) (.node (some 299) (.node (some
  444) .nil .nil) .nil) (.node (some 537) (.node (some 56) .nil .nil) .nil))) (.node (some 109)
  (.node (some 249) (.node (some 488) (.node (some 165) .nil .nil) .nil) (.node (some 282)
  (.node (some 28) .nil .nil) .nil)) (.node (some 380) (.node (some 697) (.node (some 296) .nil
  .nil) .nil) (.node (some 454) (.node (some 312) .nil .nil) .nil)))) (.node (some 110) (.node
  (some 425) (.node (some 532) (.node (some 360) (.node (some 441) .nil .nil) (.node (some 696)
  .nil .nil)) (.node (some 114) (.node (some 697) .nil .nil) .nil)) (.node (some 252) (.node
  (some 427) (.node (some 163) .nil .nil) .nil) (.node (some 326) (.node (some 184) .nil .nil)
  .nil))) (.node (some 277) (.node (some 377) (.node (some 1) (.node (some 316) .nil .nil) .nil)
  (.node (some 410) (.node (some 652) .nil .nil) .nil)) (.node (some 508) (.node (some 316)
  (.node (some 424) .nil .nil) .nil) (.node (some 20) (.node (some 440) .nil .nil) .nil)))))
  (.node (some 359) (.node (some 486) (.node (some 361) (.node (some 469) (.node (some 296)
  (.node (some 377) .nil .nil) (.node (some 632) .nil .nil)) (.node (some 494) (.node (some 36)
  .nil .nil) .nil)) (.node (some 165) (.node (some 364) (.node (some 508) .nil .nil) .nil)
  (.node (some 262) (.node (some 120) .nil .nil) .nil))) (.node (some 141) (.node (some 313)
  (.node (some 36) (.node (some 252) .nil .nil) .nil) (.node (some 346) (.node (some 588) .nil
  .nil) .nil)) (.node (some 444) (.node (some 238) (.node (some 360) .nil .nil) .nil) (.node
  (some 518) (.node (some 376) .nil .nil) .nil)))) (.node (some 233) (.node (some 489) (.node
  (some 697) (.node (some 424) (.node (some 505) .nil .nil) .nil) (.node (some 146) (.node (some
  1) .nil .nil) .nil)) (.node (some 316) (.node (some 491) (.node (some 1) .nil .nil) .nil)
  (.node (some 390) (.node (some 248) .nil .nil) .nil))) (.node (some 341) (.node (some 441)
  (.node (some 235) (.node (some 380) .nil .nil) .nil) (.node (some 474) (.node (some 697) .nil
  .nil) .nil)) (.node (some 163) (.node (some 366) (.node (some 488) .nil .nil) .nil) (.node
  (some 249) (.node (some 504) .nil .nil) .nil)))))) (.node (some 262) (.node (some 326) (.node
  (some 454) (.node (some 330) (.node (some 438) (.node (some 264) (.node (some 345) .nil .nil)
  (.node (some 600) .nil .nil)) (.node (some 463) (.node (some 46) .nil .nil) .nil)) (.node
  (some 119) (.node (some 331) (.node (some 476) .nil .nil) .nil) (.node (some 1) (.node (some
  88) .nil .nil) .nil))) (.node (some 33) (.node (some 281) (.node (some 520) (.node (some 150)
  .nil .nil) .nil) (.node (some 314) (.node (some 556) .nil .nil) .nil)) (.node (some 412)
  (.node (some 136) (.node (some 328) .nil .nil) .nil) (.node (some 486) (.node (some 344) .nil
  .nil) .nil)))) (.node (some 131) (.node (some 457) (.node (some 1) (.node (some 392) (.node
  (some 473) .nil .nil) .nil) (.node (some 38) (.node (some 0) .nil .nil) .nil)) (.node (some
  284) (.node (some 459) (.node (some 1) .nil .nil) .nil) (.node (some 359) (.node (some 216)
  .nil .nil) .nil))) (.node (some 309) (.node (some 409) (.node (some 138) (.node (some 348)
  .nil .nil) .nil) (.node (some 442) (.node (some 684) .nil .nil) .nil)) (.node (some 118)
  (.node (some 334) (.node (some 456) .nil .nil) .nil) (.node (some 1) (.node (some 472) .nil
  .nil) .nil))))) (.node (some 390) (.node (some 518) (.node (some 393) (.node (some 501) (.node
  (some 328) (.node (some 409) .nil .nil) (.node (some 665) .nil .nil)) (.node (some 537) (.node
  (some 63) .nil .nil) .nil)) (.node (some 150) (.node (some 395) (.node (some 118) .nil .nil)
  .nil) (.node (some 294) (.node (some 152) .nil .nil) .nil))) (.node (some 245) (.node (some
  345) (.node (some 126) (.node (some 284) .nil .nil) .nil) (.node (some 378) (.node (some 620)
  .nil .nil) .nil)) (.node (some 476) (.node (some 270) (.node (some 392) .nil .nil) .nil)
  (.node (some 46) (.node (some 408) .nil .nil) .nil)))) (.node (some 265) (.node (some 521)
  (.node (some 152) (.node (some 456) (.node (some 119) .nil .nil) .nil) (.node (some 250)
  (.node (some 697) .nil .nil) .nil)) (.node (some 348) (.node (some 523) (.node (some 264) .nil
  .nil) .nil) (.node (some 422) (.node (some 280) .nil .nil) .nil))) (.node (some 373) (.node
  (some 473) (.node (some 267) (.node (some 412) .nil .nil) .nil) (.node (some 506) (.node (some
  24) .nil .nil) .nil)) (.node (some 1) (.node (some 398) (.node (some 520) .nil .nil) .nil)
  (.node (some 281) (.node (some 536) .nil .nil) .nil)))))))) (.node (some 126) (.node (some 1)
  (.node (some 697) (.node (some 286) (.node (some 414) (.node (some 289) (.node (some 397)
  (.node (some 152) (.node (some 305) .nil .nil) (.node (some 560) .nil .nil)) (.node (some 422)
  (.node (some 1) .nil .nil) .nil)) (.node (some 497) (.node (some 291) (.node (some 436) .nil
  .nil) .nil) (.node (some 529) (.node (some 48) .nil .nil) .nil))) (.node (some 123) (.node
  (some 241) (.node (some 480) (.node (some 1) .nil .nil) .nil) (.node (some 274) (.node (some
  20) .nil .nil) .nil)) (.node (some 372) (.node (some 0) (.node (some 288) .nil .nil) .nil)
  (.node (some 446) (.node (some 304) .nil .nil) .nil)))) (.node (some 124) (.node (some 417)
  (.node (some 524) (.node (some 352) (.node (some 433) .nil .nil) (.node (some 688) .nil .nil))
  (.node (some 697) (.node (some 87) .nil .nil) .nil)) (.node (some 244) (.node (some 419)
  (.node (some 1) .nil .nil) .nil) (.node (some 318) (.node (some 176) .nil .nil) .nil))) (.node
  (some 269) (.node (some 369) (.node (some 164) (.node (some 308) .nil .nil) .nil) (.node (some
  402) (.node (some 644) .nil .nil) .nil)) (.node (some 500) (.node (some 294) (.node (some 416)
  .nil .nil) .nil) (.node (some 42) (.node (some 432) .nil .nil) .nil))))) (.node (some 350)
  (.node (some 478) (.node (some 353) (.node (some 461) (.node (some 288) (.node (some 369) .nil
  .nil) (.node (some 624) .nil .nil)) (.node (some 486) (.node (some 1) .nil .nil) .nil)) (.node
  (some 1) (.node (some 355) (.node (some 500) .nil .nil) .nil) (.node (some 254) (.node (some
  112) .nil .nil) .nil))) (.node (some 133) (.node (some 305) (.node (some 1) (.node (some 244)
  .nil .nil) .nil) (.node (some 338) (.node (some 580) .nil .nil) .nil)) (.node (some 436)
  (.node (some 1) (.node (some 352) .nil .nil) .nil) (.node (some 510) (.node (some 368) .nil
  .nil) .nil)))) (.node (some 155) (.node (some 481) (.node (some 0) (.node (some 416) (.node
  (some 497) .nil .nil) .nil) (.node (some 138) (.node (some 151) .nil .nil) .nil)) (.node (some
  308) (.node (some 483) (.node (some 152) .nil .nil) .nil) (.node (some 382) (.node (some 240)
  .nil .nil) .nil))) (.node (some 333) (.node (some 433) (.node (some 1) (.node (some 372) .nil
  .nil) .nil) (.node (some 466) (.node (some 39) .nil .nil) .nil)) (.node (some 1) (.node (some
  359) (.node (some 480) .nil .nil) .nil) (.node (some 241) (.node (some 496) .nil .nil)
  .nil)))))) (.node (some 254) (.node (some 318) (.node (some 446) (.node (some 321) (.node
  (some 429) (.node (some 256) (.node (some 337) .nil .nil) (.node (some 592) .nil .nil)) (.node
  (some 454) (.node (some 38) .nil .nil) .nil)) (.node (some 540) (.node (some 323) (.node (some
  468) .nil .nil) .nil) (.node (some 46) (.node (some 80) .nil .nil) .nil))) (.node (some 0)
  (.node (some 273) (.node (some 512) (.node (some 142) .nil .nil) .nil) (.node (some 316)
  (.node (some 548) .nil .nil) .nil)) (.node (some 404) (.node (some 1) (.node (some 320) .nil
  .nil) .nil) (.node (some 478) (.node (some 336) .nil .nil) .nil)))) (.node (some 1) (.node
  (some 449) (.node (some 41) (.node (some 384) (.node (some 465) .nil .nil) .nil) (.node (some
  1) (.node (some 1) .nil .nil) .nil)) (.node (some 276) (.node (some 451) (.node (some 44) .nil
  .nil) .nil) (.node (some 350) (.node (some 209) .nil .nil) .nil))) (.node (some 301) (.node
  (some 401) (.node (some 130) (.node (some 340) .nil .nil) .nil) (.node (some 434) (.node (some
  676) .nil .nil) .nil)) (.node (some 1) (.node (some 326) (.node (some 448) .nil .nil) .nil)
  (.node (some 42) (.node (some 464) .nil .nil) .nil))))) (.node (some 382) (.node (some 510)
  (.node (some 385) (.node (some 493) (.node (some 320) (.node (some 401) .nil .nil) (.node
  (some 656) .nil .nil)) (.node (some 518) (.node (some 55) .nil .nil) .nil)) (.node (some 142)
  (.node (some 387) (.node (some 1) .nil .nil) .nil) (.node (some 286) (.node (some 144) .nil
  .nil) .nil))) (.node (some 237) (.node (some 337) (.node (some 118) (.node (some 276) .nil
  .nil) .nil) (.node (some 370) (.node (some 612) .nil .nil) .nil)) (.node (some 468) (.node
  (some 262) (.node (some 384) .nil .nil) .nil) (.node (some 38) (.node (some 400) .nil .nil)
  .nil)))) (.node (some 257) (.node (some 513) (.node (some 144) (.node (some 448) (.node (some
  540) .nil .nil) .nil) (.node (some 242) (.node (some 149) .nil .nil) .nil)) (.node (some 340)
  (.node (some 515) (.node (some 256) .nil .nil) .nil) (.node (some 414) (.node (some 272) .nil
  .nil) .nil))) (.node (some 365) (.node (some 465) (.node (some 259) (.node (some 404) .nil
  .nil) .nil) (.node (some 498) (.node (some 16) .nil .nil) .nil)) (.node (some 44) (.node (some
  390) (.node (some 512) .nil .nil) .nil) (.node (some 273) (.node (some 528) .nil .nil)
  .nil))))))) (.node (some 141) (.node (some 238) (.node (some 316) (.node (some 430) (.node
  (some 305) (.node (some 413) (.node (some 240) (.node (some 321) .nil .nil) (.node (some 576)
  .nil .nil)) (.node (some 438) (.node (some 43) .nil .nil) .nil)) (.node (some 513) (.node
  (some 307) (.node (some 452) .nil .nil) .nil) (.node (some 1) (.node (some 64) .nil .nil)
  .nil))) (.node (some 1) (.node (some 257) (.node (some 496) (.node (some 1) .nil .nil) .nil)
  (.node (some 290) (.node (some 14) .nil .nil) .nil)) (.node (some 388) (.node (some 159)
  (.node (some 304) .nil .nil) .nil) (.node (some 463) (.node (some 320) .nil .nil) .nil))))
  (.node (some 1) (.node (some 433) (.node (some 540) (.node (some 368) (.node (some 449) .nil
  .nil) .nil) (.node (some 1) (.node (some 36) .nil .nil) .nil)) (.node (some 260) (.node (some
  435) (.node (some 1) .nil .nil) .nil) (.node (some 334) (.node (some 192) .nil .nil) .nil)))
  (.node (some 285) (.node (some 385) (.node (some 35) (.node (some 324) .nil .nil) .nil) (.node
  (some 418) (.node (some 660) .nil .nil) .nil)) (.node (some 516) (.node (some 310) (.node
  (some 432) .nil .nil) .nil) (.node (some 28) (.node (some 448) .nil .nil) .nil))))) (.node
  (some 366) (.node (some 494) (.node (some 369) (.node (some 477) (.node (some 304) (.node
  (some 385) .nil .nil) (.node (some 640) .nil .nil)) (.node (some 503) (.node (some 44) .nil
  .nil) .nil)) (.node (some 1) (.node (some 371) (.node (some 516) .nil .nil) .nil) (.node (some
  270) (.node (some 128) .nil .nil) .nil))) (.node (some 149) (.node (some 321) (.node (some 44)
  (.node (some 260) .nil .nil) .nil) (.node (some 354) (.node (some 596) .nil .nil) .nil))
  (.node (some 452) (.node (some 246) (.node (some 368) .nil .nil) .nil) (.node (some 537)
  (.node (some 384) .nil .nil) .nil)))) (.node (some 241) (.node (some 497) (.node (some 1)
  (.node (some 432) (.node (some 513) .nil .nil) .nil) (.node (some 154) (.node (some 133) .nil
  .nil) .nil)) (.node (some 324) (.node (some 499) (.node (some 240) .nil .nil) .nil) (.node
  (some 398) (.node (some 256) .nil .nil) .nil))) (.node (some 349) (.node (some 449) (.node
  (some 243) (.node (some 388) .nil .nil) .nil) (.node (some 482) (.node (some 1) .nil .nil)
  .nil)) (.node (some 1) (.node (some 374) (.node (some 496) .nil .nil) .nil) (.node (some 257)
  (.node (some 512) .nil .nil) .nil)))))) (.node (some 270) (.node (some 334) (.node (some 463)
  (.node (some 337) (.node (some 445) (.node (some 272) (.node (some 353) .nil .nil) (.node
  (some 608) .nil .nil)) (.node (some 470) (.node (some 33) .nil .nil) .nil)) (.node (some 127)
  (.node (some 339) (.node (some 484) .nil .nil) .nil) (.node (some 238) (.node (some 96) .nil
  .nil) .nil))) (.node (some 41) (.node (some 289) (.node (some 527) (.node (some 0) .nil .nil)
  .nil) (.node (some 322) (.node (some 564) .nil .nil) .nil)) (.node (some 420) (.node (some
  144) (.node (some 336) .nil .nil) .nil) (.node (some 494) (.node (some 352) .nil .nil)
  .nil)))) (.node (some 139) (.node (some 465) (.node (some 1) (.node (some 400) (.node (some
  481) .nil .nil) .nil) (.node (some 46) (.node (some 135) .nil .nil) .nil)) (.node (some 292)
  (.node (some 467) (.node (some 136) .nil .nil) .nil) (.node (some 366) (.node (some 224) .nil
  .nil) .nil))) (.node (some 317) (.node (some 417) (.node (some 146) (.node (some 356) .nil
  .nil) .nil) (.node (some 450) (.node (some 692) .nil .nil) .nil)) (.node (some 126) (.node
  (some 343) (.node (some 464) .nil .nil) .nil) (.node (some 1) (.node (some 480) .nil .nil)
  .nil))))) (.node (some 398) (.node (some 537) (.node (some 401) (.node (some 509) (.node (some
  336) (.node (some 417) .nil .nil) (.node (some 672) .nil .nil)) (.node (some 1) (.node (some
  71) .nil .nil) .nil)) (.node (some 0) (.node (some 403) (.node (some 126) .nil .nil) .nil)
  (.node (some 316) (.node (some 160) .nil .nil) .nil))) (.node (some 253) (.node (some 353)
  (.node (some 112) (.node (some 292) .nil .nil) .nil) (.node (some 386) (.node (some 628) .nil
  .nil) .nil)) (.node (some 484) (.node (some 278) (.node (some 400) .nil .nil) .nil) (.node
  (some 15) (.node (some 416) .nil .nil) .nil)))) (.node (some 273) (.node (some 540) (.node
  (some 1) (.node (some 464) (.node (some 127) .nil .nil) .nil) (.node (some 258) (.node (some
  1) .nil .nil) .nil)) (.node (some 356) (.node (some 0) (.node (some 272) .nil .nil) .nil)
  (.node (some 430) (.node (some 288) .nil .nil) .nil))) (.node (some 381) (.node (some 481)
  (.node (some 275) (.node (some 420) .nil .nil) .nil) (.node (some 514) (.node (some 32) .nil
  .nil) .nil)) (.node (some 136) (.node (some 406) (.node (some 527) .nil .nil) .nil) (.node
  (some 289) (.node (some 544) .nil .nil) .nil))))))))))) (.node (some 1) (.node (some 1) (.node
  (some 1) (.node (some 1) (.node (some 0) (.node (some 144) (.node (some 273) (.node (some 401)
  (.node (some 276) (.node (some 384) (.node (some 139) (.node (some 292) .nil .nil) (.node
  (some 547) .nil .nil)) (.node (some 409) (.node (some 530) .nil .nil) .nil)) (.node (some 484)
  (.node (some 278) (.node (some 423) .nil .nil) .nil) (.node (some 517) (.node (some 35) .nil
  .nil) .nil))) (.node (some 1) (.node (some 1) (.node (some 467) (.node (some 1) .nil .nil)
  .nil) (.node (some 261) (.node (some 1) .nil .nil) .nil)) (.node (some 359) (.node (some 116)
  (.node (some 275) .nil .nil) .nil) (.node (some 433) (.node (some 291) .nil .nil) .nil))))
  (.node (some 540) (.node (some 404) (.node (some 512) (.node (some 339) (.node (some 420) .nil
  .nil) (.node (some 675) .nil .nil)) (.node (some 1) (.node (some 74) .nil .nil) .nil)) (.node
  (some 1) (.node (some 406) (.node (some 0) .nil .nil) .nil) (.node (some 305) (.node (some
  163) .nil .nil) .nil))) (.node (some 256) (.node (some 356) (.node (some 697) (.node (some
  295) .nil .nil) .nil) (.node (some 389) (.node (some 631) .nil .nil) .nil)) (.node (some 487)
  (.node (some 281) (.node (some 403) .nil .nil) .nil) (.node (some 18) (.node (some 419) .nil
  .nil) .nil))))) (.node (some 337) (.node (some 465) (.node (some 340) (.node (some 448) (.node
  (some 275) (.node (some 356) .nil .nil) (.node (some 611) .nil .nil)) (.node (some 473) (.node
  (some 36) .nil .nil) .nil)) (.node (some 1) (.node (some 343) (.node (some 487) .nil .nil)
  .nil) (.node (some 241) (.node (some 99) .nil .nil) .nil))) (.node (some 44) (.node (some 292)
  (.node (some 530) (.node (some 1) .nil .nil) .nil) (.node (some 325) (.node (some 568) .nil
  .nil) .nil)) (.node (some 423) (.node (some 147) (.node (some 339) .nil .nil) .nil) (.node
  (some 497) (.node (some 355) .nil .nil) .nil)))) (.node (some 142) (.node (some 468) (.node
  (some 116) (.node (some 403) (.node (some 484) .nil .nil) .nil) (.node (some 1) (.node (some
  138) .nil .nil) .nil)) (.node (some 295) (.node (some 470) (.node (some 139) .nil .nil) .nil)
  (.node (some 369) (.node (some 227) .nil .nil) .nil))) (.node (some 320) (.node (some 420)
  (.node (some 149) (.node (some 359) .nil .nil) .nil) (.node (some 453) (.node (some 695) .nil
  .nil) .nil)) (.node (some 0) (.node (some 345) (.node (some 467) .nil .nil) .nil) (.node (some
  1) (.node (some 483) .nil .nil) .nil)))))) (.node (some 241) (.node (some 305) (.node (some
  433) (.node (some 308) (.node (some 416) (.node (some 243) (.node (some 324) .nil .nil) (.node
  (some 579) .nil .nil)) (.node (some 441) (.node (some 46) .nil .nil) .nil)) (.node (some 516)
  (.node (some 310) (.node (some 455) .nil .nil) .nil) (.node (some 33) (.node (some 67) .nil
  .nil) .nil))) (.node (some 1) (.node (some 260) (.node (some 499) (.node (some 129) .nil .nil)
  .nil) (.node (some 293) (.node (some 17) .nil .nil) .nil)) (.node (some 391) (.node (some 162)
  (.node (some 307) .nil .nil) .nil) (.node (some 465) (.node (some 323) .nil .nil) .nil))))
  (.node (some 1) (.node (some 436) (.node (some 1) (.node (some 371) (.node (some 452) .nil
  .nil) .nil) (.node (some 160) (.node (some 39) .nil .nil) .nil)) (.node (some 263) (.node
  (some 438) (.node (some 1) .nil .nil) .nil) (.node (some 337) (.node (some 195) .nil .nil)
  .nil))) (.node (some 288) (.node (some 388) (.node (some 38) (.node (some 327) .nil .nil)
  .nil) (.node (some 421) (.node (some 663) .nil .nil) .nil)) (.node (some 519) (.node (some
  313) (.node (some 435) .nil .nil) .nil) (.node (some 31) (.node (some 451) .nil .nil)
  .nil))))) (.node (some 369) (.node (some 497) (.node (some 372) (.node (some 480) (.node (some
  307) (.node (some 388) .nil .nil) (.node (some 643) .nil .nil)) (.node (some 505) (.node (some
  697) .nil .nil) .nil)) (.node (some 129) (.node (some 374) (.node (some 519) .nil .nil) .nil)
  (.node (some 273) (.node (some 131) .nil .nil) .nil))) (.node (some 152) (.node (some 324)
  (.node (some 697) (.node (some 263) .nil .nil) .nil) (.node (some 357) (.node (some 599) .nil
  .nil) .nil)) (.node (some 455) (.node (some 249) (.node (some 371) .nil .nil) .nil) (.node
  (some 540) (.node (some 387) .nil .nil) .nil)))) (.node (some 244) (.node (some 500) (.node
  (some 131) (.node (some 435) (.node (some 516) .nil .nil) .nil) (.node (some 697) (.node (some
  136) .nil .nil) .nil)) (.node (some 327) (.node (some 503) (.node (some 243) .nil .nil) .nil)
  (.node (some 401) (.node (some 259) .nil .nil) .nil))) (.node (some 352) (.node (some 452)
  (.node (some 246) (.node (some 391) .nil .nil) .nil) (.node (some 485) (.node (some 3) .nil
  .nil) .nil)) (.node (some 1) (.node (some 377) (.node (some 499) .nil .nil) .nil) (.node (some
  260) (.node (some 515) .nil .nil) .nil))))))) (.node (some 1) (.node (some 1) (.node (some
  289) (.node (some 417) (.node (some 292) (.node (some 400) (.node (some 155) (.node (some 308)
  .nil .nil) (.node (some 563) .nil .nil)) (.node (some 425) (.node (some 1) .nil .nil) .nil))
  (.node (some 500) (.node (some 294) (.node (some 439) .nil .nil) .nil) (.node (some 532)
  (.node (some 51) .nil .nil) .nil))) (.node (some 126) (.node (some 244) (.node (some 483)
  (.node (some 160) .nil .nil) .nil) (.node (some 277) (.node (some 23) .nil .nil) .nil)) (.node
  (some 375) (.node (some 110) (.node (some 291) .nil .nil) .nil) (.node (some 449) (.node (some
  307) .nil .nil) .nil)))) (.node (some 127) (.node (some 420) (.node (some 527) (.node (some
  355) (.node (some 436) .nil .nil) (.node (some 691) .nil .nil)) (.node (some 109) (.node (some
  90) .nil .nil) .nil)) (.node (some 247) (.node (some 422) (.node (some 158) .nil .nil) .nil)
  (.node (some 321) (.node (some 179) .nil .nil) .nil))) (.node (some 272) (.node (some 372)
  (.node (some 697) (.node (some 311) .nil .nil) .nil) (.node (some 406) (.node (some 647) .nil
  .nil) .nil)) (.node (some 503) (.node (some 297) (.node (some 419) .nil .nil) .nil) (.node
  (some 45) (.node (some 435) .nil .nil) .nil))))) (.node (some 353) (.node (some 481) (.node
  (some 356) (.node (some 464) (.node (some 291) (.node (some 372) .nil .nil) (.node (some 627)
  .nil .nil)) (.node (some 489) (.node (some 1) .nil .nil) .nil)) (.node (some 160) (.node (some
  359) (.node (some 503) .nil .nil) .nil) (.node (some 257) (.node (some 115) .nil .nil) .nil)))
  (.node (some 136) (.node (some 308) (.node (some 1) (.node (some 247) .nil .nil) .nil) (.node
  (some 341) (.node (some 583) .nil .nil) .nil)) (.node (some 439) (.node (some 233) (.node
  (some 355) .nil .nil) .nil) (.node (some 513) (.node (some 371) .nil .nil) .nil)))) (.node
  (some 0) (.node (some 484) (.node (some 110) (.node (some 419) (.node (some 500) .nil .nil)
  .nil) (.node (some 141) (.node (some 154) .nil .nil) .nil)) (.node (some 311) (.node (some
  486) (.node (some 155) .nil .nil) .nil) (.node (some 385) (.node (some 243) .nil .nil) .nil)))
  (.node (some 336) (.node (some 436) (.node (some 1) (.node (some 375) .nil .nil) .nil) (.node
  (some 469) (.node (some 42) .nil .nil) .nil)) (.node (some 158) (.node (some 361) (.node (some
  483) .nil .nil) .nil) (.node (some 244) (.node (some 499) .nil .nil) .nil)))))) (.node (some
  257) (.node (some 321) (.node (some 449) (.node (some 324) (.node (some 432) (.node (some 259)
  (.node (some 340) .nil .nil) (.node (some 595) .nil .nil)) (.node (some 457) (.node (some 41)
  .nil .nil) .nil)) (.node (some 1) (.node (some 326) (.node (some 471) .nil .nil) .nil) (.node
  (some 1) (.node (some 83) .nil .nil) .nil))) (.node (some 1) (.node (some 276) (.node (some
  515) (.node (some 145) .nil .nil) .nil) (.node (some 309) (.node (some 551) .nil .nil) .nil))
  (.node (some 407) (.node (some 131) (.node (some 323) .nil .nil) .nil) (.node (some 481)
  (.node (some 339) .nil .nil) .nil)))) (.node (some 1) (.node (some 452) (.node (some 44)
  (.node (some 387) (.node (some 468) .nil .nil) .nil) (.node (some 33) (.node (some 111) .nil
  .nil) .nil)) (.node (some 279) (.node (some 454) (.node (some 697) .nil .nil) .nil) (.node
  (some 353) (.node (some 211) .nil .nil) .nil))) (.node (some 304) (.node (some 404) (.node
  (some 133) (.node (some 343) .nil .nil) .nil) (.node (some 438) (.node (some 679) .nil .nil)
  .nil)) (.node (some 1) (.node (some 330) (.node (some 451) .nil .nil) .nil) (.node (some 45)
  (.node (some 467) .nil .nil) .nil))))) (.node (some 385) (.node (some 513) (.node (some 388)
  (.node (some 496) (.node (some 323) (.node (some 404) .nil .nil) (.node (some 659) .nil .nil))
  (.node (some 521) (.node (some 58) .nil .nil) .nil)) (.node (some 145) (.node (some 390)
  (.node (some 1) .nil .nil) .nil) (.node (some 289) (.node (some 147) .nil .nil) .nil))) (.node
  (some 240) (.node (some 340) (.node (some 121) (.node (some 279) .nil .nil) .nil) (.node (some
  373) (.node (some 615) .nil .nil) .nil)) (.node (some 471) (.node (some 265) (.node (some 387)
  .nil .nil) .nil) (.node (some 41) (.node (some 403) .nil .nil) .nil)))) (.node (some 260)
  (.node (some 516) (.node (some 147) (.node (some 451) (.node (some 1) .nil .nil) .nil) (.node
  (some 245) (.node (some 152) .nil .nil) .nil)) (.node (some 343) (.node (some 518) (.node
  (some 259) .nil .nil) .nil) (.node (some 417) (.node (some 275) .nil .nil) .nil))) (.node
  (some 368) (.node (some 468) (.node (some 262) (.node (some 407) .nil .nil) .nil) (.node (some
  501) (.node (some 19) .nil .nil) .nil)) (.node (some 697) (.node (some 393) (.node (some 515)
  .nil .nil) .nil) (.node (some 276) (.node (some 531) .nil .nil) .nil)))))))) (.node (some 121)
  (.node (some 697) (.node (some 152) (.node (some 281) (.node (some 409) (.node (some 284)
  (.node (some 392) (.node (some 147) (.node (some 300) .nil .nil) (.node (some 555) .nil .nil))
  (.node (some 417) (.node (some 538) .nil .nil) .nil)) (.node (some 492) (.node (some 286)
  (.node (some 431) .nil .nil) .nil) (.node (some 524) (.node (some 43) .nil .nil) .nil)))
  (.node (some 118) (.node (some 236) (.node (some 475) (.node (some 0) .nil .nil) .nil) (.node
  (some 269) (.node (some 1) .nil .nil) .nil)) (.node (some 367) (.node (some 124) (.node (some
  283) .nil .nil) .nil) (.node (some 441) (.node (some 299) .nil .nil) .nil)))) (.node (some
  119) (.node (some 412) (.node (some 520) (.node (some 347) (.node (some 428) .nil .nil) (.node
  (some 683) .nil .nil)) (.node (some 123) (.node (some 82) .nil .nil) .nil)) (.node (some 239)
  (.node (some 414) (.node (some 697) .nil .nil) .nil) (.node (some 313) (.node (some 171) .nil
  .nil) .nil))) (.node (some 264) (.node (some 364) (.node (some 159) (.node (some 303) .nil
  .nil) .nil) (.node (some 397) (.node (some 639) .nil .nil) .nil)) (.node (some 495) (.node
  (some 289) (.node (some 411) .nil .nil) .nil) (.node (some 37) (.node (some 427) .nil .nil)
  .nil))))) (.node (some 345) (.node (some 473) (.node (some 348) (.node (some 456) (.node (some
  283) (.node (some 364) .nil .nil) (.node (some 619) .nil .nil)) (.node (some 481) (.node (some
  44) .nil .nil) .nil)) (.node (some 0) (.node (some 350) (.node (some 495) .nil .nil) .nil)
  (.node (some 249) (.node (some 107) .nil .nil) .nil))) (.node (some 1) (.node (some 300)
  (.node (some 538) (.node (some 239) .nil .nil) .nil) (.node (some 333) (.node (some 575) .nil
  .nil) .nil)) (.node (some 431) (.node (some 155) (.node (some 347) .nil .nil) .nil) (.node
  (some 505) (.node (some 364) .nil .nil) .nil)))) (.node (some 150) (.node (some 476) (.node
  (some 124) (.node (some 411) (.node (some 492) .nil .nil) .nil) (.node (some 133) (.node (some
  146) .nil .nil) .nil)) (.node (some 303) (.node (some 478) (.node (some 147) .nil .nil) .nil)
  (.node (some 377) (.node (some 235) .nil .nil) .nil))) (.node (some 328) (.node (some 428)
  (.node (some 697) (.node (some 367) .nil .nil) .nil) (.node (some 461) (.node (some 34) .nil
  .nil) .nil)) (.node (some 697) (.node (some 353) (.node (some 475) .nil .nil) .nil) (.node
  (some 236) (.node (some 491) .nil .nil) .nil)))))) (.node (some 249) (.node (some 313) (.node
  (some 441) (.node (some 316) (.node (some 424) (.node (some 251) (.node (some 332) .nil .nil)
  (.node (some 587) .nil .nil)) (.node (some 449) (.node (some 33) .nil .nil) .nil)) (.node
  (some 524) (.node (some 318) (.node (some 463) .nil .nil) .nil) (.node (some 41) (.node (some
  75) .nil .nil) .nil))) (.node (some 163) (.node (some 268) (.node (some 507) (.node (some 137)
  .nil .nil) .nil) (.node (some 301) (.node (some 543) .nil .nil) .nil)) (.node (some 399)
  (.node (some 1) (.node (some 315) .nil .nil) .nil) (.node (some 473) (.node (some 331) .nil
  .nil) .nil)))) (.node (some 165) (.node (some 444) (.node (some 36) (.node (some 379) (.node
  (some 460) .nil .nil) .nil) (.node (some 0) (.node (some 697) .nil .nil) .nil)) (.node (some
  271) (.node (some 446) (.node (some 39) .nil .nil) .nil) (.node (some 345) (.node (some 203)
  .nil .nil) .nil))) (.node (some 296) (.node (some 396) (.node (some 46) (.node (some 335) .nil
  .nil) .nil) (.node (some 429) (.node (some 671) .nil .nil) .nil)) (.node (some 538) (.node
  (some 321) (.node (some 443) .nil .nil) .nil) (.node (some 37) (.node (some 459) .nil .nil)
  .nil))))) (.node (some 377) (.node (some 505) (.node (some 380) (.node (some 488) (.node (some
  315) (.node (some 396) .nil .nil) (.node (some 651) .nil .nil)) (.node (some 513) (.node (some
  50) .nil .nil) .nil)) (.node (some 137) (.node (some 382) (.node (some 538) .nil .nil) .nil)
  (.node (some 281) (.node (some 139) .nil .nil) .nil))) (.node (some 1) (.node (some 332)
  (.node (some 1) (.node (some 271) .nil .nil) .nil) (.node (some 365) (.node (some 607) .nil
  .nil) .nil)) (.node (some 463) (.node (some 257) (.node (some 379) .nil .nil) .nil) (.node
  (some 33) (.node (some 395) .nil .nil) .nil)))) (.node (some 252) (.node (some 508) (.node
  (some 139) (.node (some 443) (.node (some 524) .nil .nil) .nil) (.node (some 237) (.node (some
  144) .nil .nil) .nil)) (.node (some 335) (.node (some 510) (.node (some 251) .nil .nil) .nil)
  (.node (some 409) (.node (some 267) .nil .nil) .nil))) (.node (some 360) (.node (some 460)
  (.node (some 254) (.node (some 399) .nil .nil) .nil) (.node (some 493) (.node (some 11) .nil
  .nil) .nil)) (.node (some 39) (.node (some 385) (.node (some 507) .nil .nil) .nil) (.node
  (some 268) (.node (some 523) .nil .nil) .nil))))))) (.node (some 136) (.node (some 233) (.node
  (some 297) (.node (some 425) (.node (some 300) (.node (some 408) (.node (some 235) (.node
  (some 316) .nil .nil) (.node (some 571) .nil .nil)) (.node (some 433) (.node (some 38) .nil
  .nil) .nil)) (.node (some 508) (.node (some 316) (.node (some 447) .nil .nil) .nil) (.node
  (some 540) (.node (some 59) .nil .nil) .nil))) (.node (some 112) (.node (some 252) (.node
  (some 491) (.node (some 0) .nil .nil) .nil) (.node (some 285) (.node (some 31) .nil .nil)
  .nil)) (.node (some 383) (.node (some 1) (.node (some 299) .nil .nil) .nil) (.node (some 457)
  (.node (some 315) .nil .nil) .nil)))) (.node (some 113) (.node (some 428) (.node (some 535)
  (.node (some 364) (.node (some 444) .nil .nil) .nil) (.node (some 1) (.node (some 1) .nil
  .nil) .nil)) (.node (some 255) (.node (some 430) (.node (some 166) .nil .nil) .nil) (.node
  (some 330) (.node (some 187) .nil .nil) .nil))) (.node (some 280) (.node (some 380) (.node
  (some 1) (.node (some 319) .nil .nil) .nil) (.node (some 413) (.node (some 655) .nil .nil)
  .nil)) (.node (some 511) (.node (some 305) (.node (some 427) .nil .nil) .nil) (.node (some 23)
  (.node (some 443) .nil .nil) .nil))))) (.node (some 361) (.node (some 489) (.node (some 364)
  (.node (some 472) (.node (some 299) (.node (some 380) .nil .nil) (.node (some 635) .nil .nil))
  (.node (some 497) (.node (some 39) .nil .nil) .nil)) (.node (some 0) (.node (some 366) (.node
  (some 511) .nil .nil) .nil) (.node (some 265) (.node (some 123) .nil .nil) .nil))) (.node
  (some 144) (.node (some 316) (.node (some 39) (.node (some 255) .nil .nil) .nil) (.node (some
  349) (.node (some 591) .nil .nil) .nil)) (.node (some 447) (.node (some 241) (.node (some 364)
  .nil .nil) .nil) (.node (some 521) (.node (some 379) .nil .nil) .nil)))) (.node (some 236)
  (.node (some 492) (.node (some 1) (.node (some 427) (.node (some 508) .nil .nil) .nil) (.node
  (some 149) (.node (some 1) .nil .nil) .nil)) (.node (some 319) (.node (some 494) (.node (some
  235) .nil .nil) .nil) (.node (some 393) (.node (some 251) .nil .nil) .nil))) (.node (some 344)
  (.node (some 444) (.node (some 238) (.node (some 383) .nil .nil) .nil) (.node (some 477)
  (.node (some 1) .nil .nil) .nil)) (.node (some 166) (.node (some 369) (.node (some 491) .nil
  .nil) .nil) (.node (some 252) (.node (some 507) .nil .nil) .nil)))))) (.node (some 265) (.node
  (some 330) (.node (some 457) (.node (some 332) (.node (some 440) (.node (some 267) (.node
  (some 348) .nil .nil) (.node (some 603) .nil .nil)) (.node (some 465) (.node (some 1) .nil
  .nil) .nil)) (.node (some 122) (.node (some 334) (.node (some 479) .nil .nil) .nil) (.node
  (some 233) (.node (some 91) .nil .nil) .nil))) (.node (some 36) (.node (some 284) (.node (some
  523) (.node (some 153) .nil .nil) .nil) (.node (some 317) (.node (some 559) .nil .nil) .nil))
  (.node (some 415) (.node (some 139) (.node (some 331) .nil .nil) .nil) (.node (some 489)
  (.node (some 347) .nil .nil) .nil)))) (.node (some 134) (.node (some 460) (.node (some 1)
  (.node (some 395) (.node (some 476) .nil .nil) .nil) (.node (some 41) (.node (some 130) .nil
  .nil) .nil)) (.node (some 287) (.node (some 463) (.node (some 131) .nil .nil) .nil) (.node
  (some 361) (.node (some 219) .nil .nil) .nil))) (.node (some 312) (.node (some 412) (.node
  (some 141) (.node (some 351) .nil .nil) .nil) (.node (some 445) (.node (some 687) .nil .nil)
  .nil)) (.node (some 121) (.node (some 337) (.node (some 459) .nil .nil) .nil) (.node (some 1)
  (.node (some 475) .nil .nil) .nil))))) (.node (some 393) (.node (some 521) (.node (some 396)
  (.node (some 504) (.node (some 331) (.node (some 412) .nil .nil) (.node (some 667) .nil .nil))
  (.node (some 540) (.node (some 66) .nil .nil) .nil)) (.node (some 153) (.node (some 398)
  (.node (some 121) .nil .nil) .nil) (.node (some 297) (.node (some 155) .nil .nil) .nil)))
  (.node (some 248) (.node (some 348) (.node (some 0) (.node (some 287) .nil .nil) .nil) (.node
  (some 381) (.node (some 623) .nil .nil) .nil)) (.node (some 479) (.node (some 273) (.node
  (some 395) .nil .nil) .nil) (.node (some 1) (.node (some 411) .nil .nil) .nil)))) (.node (some
  268) (.node (some 524) (.node (some 155) (.node (some 459) (.node (some 122) .nil .nil) .nil)
  (.node (some 253) (.node (some 1) .nil .nil) .nil)) (.node (some 351) (.node (some 537) (.node
  (some 267) .nil .nil) .nil) (.node (some 425) (.node (some 283) .nil .nil) .nil))) (.node
  (some 376) (.node (some 476) (.node (some 270) (.node (some 415) .nil .nil) .nil) (.node (some
  509) (.node (some 27) .nil .nil) .nil)) (.node (some 131) (.node (some 401) (.node (some 523)
  .nil .nil) .nil) (.node (some 284) (.node (some 539) .nil .nil) .nil))))))))) (.node (some 1)
  (.node (some 117) (.node (some 111) (.node (some 148) (.node (some 277) (.node (some 406)
  (.node (some 280) (.node (some 388) (.node (some 143) (.node (some 296) .nil .nil) (.node
  (some 551) .nil .nil)) (.node (some 413) (.node (some 534) .nil .nil) .nil)) (.node (some 488)
  (.node (some 282) (.node (some 427) .nil .nil) .nil) (.node (some 521) (.node (some 39) .nil
  .nil) .nil))) (.node (some 1) (.node (some 1) (.node (some 471) (.node (some 112) .nil .nil)
  .nil) (.node (some 265) (.node (some 1) .nil .nil) .nil)) (.node (some 364) (.node (some 120)
  (.node (some 279) .nil .nil) .nil) (.node (some 438) (.node (some 295) .nil .nil) .nil))))
  (.node (some 1) (.node (some 408) (.node (some 516) (.node (some 343) (.node (some 424) .nil
  .nil) (.node (some 679) .nil .nil)) (.node (some 119) (.node (some 78) .nil .nil) .nil))
  (.node (some 235) (.node (some 410) (.node (some 111) .nil .nil) .nil) (.node (some 309)
  (.node (some 167) .nil .nil) .nil))) (.node (some 260) (.node (some 360) (.node (some 1)
  (.node (some 299) .nil .nil) .nil) (.node (some 393) (.node (some 635) .nil .nil) .nil))
  (.node (some 491) (.node (some 285) (.node (some 407) .nil .nil) .nil) (.node (some 33) (.node
  (some 423) .nil .nil) .nil))))) (.node (some 341) (.node (some 469) (.node (some 344) (.node
  (some 452) (.node (some 279) (.node (some 360) .nil .nil) (.node (some 615) .nil .nil)) (.node
  (some 477) (.node (some 40) .nil .nil) .nil)) (.node (some 112) (.node (some 346) (.node (some
  491) .nil .nil) .nil) (.node (some 245) (.node (some 103) .nil .nil) .nil))) (.node (some 0)
  (.node (some 296) (.node (some 534) (.node (some 235) .nil .nil) .nil) (.node (some 330)
  (.node (some 571) .nil .nil) .nil)) (.node (some 427) (.node (some 151) (.node (some 343) .nil
  .nil) .nil) (.node (some 501) (.node (some 359) .nil .nil) .nil)))) (.node (some 146) (.node
  (some 472) (.node (some 120) (.node (some 407) (.node (some 488) .nil .nil) .nil) (.node (some
  129) (.node (some 142) .nil .nil) .nil)) (.node (some 299) (.node (some 474) (.node (some 143)
  .nil .nil) .nil) (.node (some 373) (.node (some 231) .nil .nil) .nil))) (.node (some 324)
  (.node (some 424) (.node (some 153) (.node (some 364) .nil .nil) .nil) (.node (some 457)
  (.node (some 1) .nil .nil) .nil)) (.node (some 111) (.node (some 349) (.node (some 471) .nil
  .nil) .nil) (.node (some 1) (.node (some 487) .nil .nil) .nil)))))) (.node (some 245) (.node
  (some 309) (.node (some 438) (.node (some 312) (.node (some 420) (.node (some 247) (.node
  (some 328) .nil .nil) (.node (some 583) .nil .nil)) (.node (some 445) (.node (some 1) .nil
  .nil) .nil)) (.node (some 520) (.node (some 314) (.node (some 459) .nil .nil) .nil) (.node
  (some 37) (.node (some 71) .nil .nil) .nil))) (.node (some 159) (.node (some 264) (.node (some
  503) (.node (some 133) .nil .nil) .nil) (.node (some 297) (.node (some 1) .nil .nil) .nil))
  (.node (some 395) (.node (some 166) (.node (some 311) .nil .nil) .nil) (.node (some 469)
  (.node (some 327) .nil .nil) .nil)))) (.node (some 161) (.node (some 440) (.node (some 1)
  (.node (some 375) (.node (some 456) .nil .nil) .nil) (.node (some 164) (.node (some 43) .nil
  .nil) .nil)) (.node (some 267) (.node (some 442) (.node (some 35) .nil .nil) .nil) (.node
  (some 341) (.node (some 199) .nil .nil) .nil))) (.node (some 292) (.node (some 392) (.node
  (some 42) (.node (some 331) .nil .nil) .nil) (.node (some 425) (.node (some 667) .nil .nil)
  .nil)) (.node (some 523) (.node (some 317) (.node (some 439) .nil .nil) .nil) (.node (some 33)
  (.node (some 455) .nil .nil) .nil))))) (.node (some 373) (.node (some 501) (.node (some 376)
  (.node (some 484) (.node (some 311) (.node (some 392) .nil .nil) (.node (some 647) .nil .nil))
  (.node (some 509) (.node (some 1) .nil .nil) .nil)) (.node (some 133) (.node (some 378) (.node
  (some 523) .nil .nil) .nil) (.node (some 277) (.node (some 135) .nil .nil) .nil))) (.node
  (some 156) (.node (some 328) (.node (some 1) (.node (some 267) .nil .nil) .nil) (.node (some
  361) (.node (some 603) .nil .nil) .nil)) (.node (some 459) (.node (some 253) (.node (some 375)
  .nil .nil) .nil) (.node (some 1) (.node (some 391) .nil .nil) .nil)))) (.node (some 248)
  (.node (some 504) (.node (some 135) (.node (some 439) (.node (some 520) .nil .nil) .nil)
  (.node (some 233) (.node (some 141) .nil .nil) .nil)) (.node (some 331) (.node (some 506)
  (.node (some 247) .nil .nil) .nil) (.node (some 406) (.node (some 263) .nil .nil) .nil)))
  (.node (some 356) (.node (some 456) (.node (some 250) (.node (some 395) .nil .nil) .nil)
  (.node (some 489) (.node (some 7) .nil .nil) .nil)) (.node (some 35) (.node (some 381) (.node
  (some 503) .nil .nil) .nil) (.node (some 264) (.node (some 519) .nil .nil) .nil))))))) (.node
  (some 132) (.node (some 1) (.node (some 293) (.node (some 421) (.node (some 296) (.node (some
  404) (.node (some 1) (.node (some 312) .nil .nil) (.node (some 568) .nil .nil)) (.node (some
  429) (.node (some 34) .nil .nil) .nil)) (.node (some 504) (.node (some 298) (.node (some 443)
  .nil .nil) .nil) (.node (some 536) (.node (some 55) .nil .nil) .nil))) (.node (some 1) (.node
  (some 248) (.node (some 487) (.node (some 164) .nil .nil) .nil) (.node (some 281) (.node (some
  27) .nil .nil) .nil)) (.node (some 379) (.node (some 114) (.node (some 295) .nil .nil) .nil)
  (.node (some 453) (.node (some 311) .nil .nil) .nil)))) (.node (some 109) (.node (some 424)
  (.node (some 531) (.node (some 359) (.node (some 440) .nil .nil) (.node (some 695) .nil .nil))
  (.node (some 113) (.node (some 94) .nil .nil) .nil)) (.node (some 251) (.node (some 426)
  (.node (some 162) .nil .nil) .nil) (.node (some 325) (.node (some 183) .nil .nil) .nil)))
  (.node (some 276) (.node (some 376) (.node (some 1) (.node (some 315) .nil .nil) .nil) (.node
  (some 409) (.node (some 651) .nil .nil) .nil)) (.node (some 507) (.node (some 301) (.node
  (some 423) .nil .nil) .nil) (.node (some 1) (.node (some 439) .nil .nil) .nil))))) (.node
  (some 357) (.node (some 485) (.node (some 360) (.node (some 468) (.node (some 295) (.node
  (some 376) .nil .nil) (.node (some 631) .nil .nil)) (.node (some 493) (.node (some 35) .nil
  .nil) .nil)) (.node (some 164) (.node (some 362) (.node (some 507) .nil .nil) .nil) (.node
  (some 261) (.node (some 119) .nil .nil) .nil))) (.node (some 141) (.node (some 312) (.node
  (some 35) (.node (some 251) .nil .nil) .nil) (.node (some 345) (.node (some 587) .nil .nil)
  .nil)) (.node (some 443) (.node (some 237) (.node (some 359) .nil .nil) .nil) (.node (some
  517) (.node (some 375) .nil .nil) .nil)))) (.node (some 1) (.node (some 488) (.node (some 114)
  (.node (some 423) (.node (some 504) .nil .nil) .nil) (.node (some 145) (.node (some 0) .nil
  .nil) .nil)) (.node (some 315) (.node (some 490) (.node (some 1) .nil .nil) .nil) (.node (some
  389) (.node (some 247) .nil .nil) .nil))) (.node (some 340) (.node (some 440) (.node (some
  234) (.node (some 379) .nil .nil) .nil) (.node (some 473) (.node (some 46) .nil .nil) .nil))
  (.node (some 162) (.node (some 365) (.node (some 487) .nil .nil) .nil) (.node (some 248)
  (.node (some 503) .nil .nil) .nil)))))) (.node (some 261) (.node (some 325) (.node (some 453)
  (.node (some 328) (.node (some 436) (.node (some 263) (.node (some 344) .nil .nil) (.node
  (some 599) .nil .nil)) (.node (some 461) (.node (some 45) .nil .nil) .nil)) (.node (some 118)
  (.node (some 330) (.node (some 475) .nil .nil) .nil) (.node (some 1) (.node (some 87) .nil
  .nil) .nil))) (.node (some 1) (.node (some 280) (.node (some 519) (.node (some 149) .nil .nil)
  .nil) (.node (some 313) (.node (some 555) .nil .nil) .nil)) (.node (some 411) (.node (some
  135) (.node (some 327) .nil .nil) .nil) (.node (some 485) (.node (some 343) .nil .nil)
  .nil)))) (.node (some 130) (.node (some 456) (.node (some 0) (.node (some 391) (.node (some
  472) .nil .nil) .nil) (.node (some 37) (.node (some 697) .nil .nil) .nil)) (.node (some 283)
  (.node (some 458) (.node (some 1) .nil .nil) .nil) (.node (some 357) (.node (some 215) .nil
  .nil) .nil))) (.node (some 308) (.node (some 408) (.node (some 137) (.node (some 347) .nil
  .nil) .nil) (.node (some 441) (.node (some 683) .nil .nil) .nil)) (.node (some 117) (.node
  (some 333) (.node (some 455) .nil .nil) .nil) (.node (some 1) (.node (some 471) .nil .nil)
  .nil))))) (.node (some 389) (.node (some 517) (.node (some 392) (.node (some 500) (.node (some
  327) (.node (some 408) .nil .nil) (.node (some 663) .nil .nil)) (.node (some 524) (.node (some
  62) .nil .nil) .nil)) (.node (some 149) (.node (some 394) (.node (some 117) .nil .nil) .nil)
  (.node (some 293) (.node (some 151) .nil .nil) .nil))) (.node (some 244) (.node (some 344)
  (.node (some 125) (.node (some 283) .nil .nil) .nil) (.node (some 377) (.node (some 619) .nil
  .nil) .nil)) (.node (some 475) (.node (some 269) (.node (some 391) .nil .nil) .nil) (.node
  (some 45) (.node (some 407) .nil .nil) .nil)))) (.node (some 264) (.node (some 520) (.node
  (some 151) (.node (some 455) (.node (some 118) .nil .nil) .nil) (.node (some 249) (.node (some
  156) .nil .nil) .nil)) (.node (some 347) (.node (some 522) (.node (some 263) .nil .nil) .nil)
  (.node (some 421) (.node (some 279) .nil .nil) .nil))) (.node (some 372) (.node (some 472)
  (.node (some 266) (.node (some 411) .nil .nil) .nil) (.node (some 505) (.node (some 23) .nil
  .nil) .nil)) (.node (some 1) (.node (some 397) (.node (some 519) .nil .nil) .nil) (.node (some
  280) (.node (some 535) .nil .nil) .nil)))))))) (.node (some 125) (.node (some 1) (.node (some
  156) (.node (some 285) (.node (some 413) (.node (some 288) (.node (some 396) (.node (some 151)
  (.node (some 304) .nil .nil) (.node (some 559) .nil .nil)) (.node (some 421) (.node (some 0)
  .nil .nil) .nil)) (.node (some 496) (.node (some 290) (.node (some 435) .nil .nil) .nil)
  (.node (some 528) (.node (some 47) .nil .nil) .nil))) (.node (some 122) (.node (some 240)
  (.node (some 479) (.node (some 1) .nil .nil) .nil) (.node (some 273) (.node (some 1) .nil
  .nil) .nil)) (.node (some 371) (.node (some 697) (.node (some 287) .nil .nil) .nil) (.node
  (some 445) (.node (some 303) .nil .nil) .nil)))) (.node (some 123) (.node (some 416) (.node
  (some 524) (.node (some 351) (.node (some 432) .nil .nil) (.node (some 687) .nil .nil)) (.node
  (some 127) (.node (some 86) .nil .nil) .nil)) (.node (some 243) (.node (some 418) (.node (some
  1) .nil .nil) .nil) (.node (some 317) (.node (some 175) .nil .nil) .nil))) (.node (some 268)
  (.node (some 368) (.node (some 163) (.node (some 307) .nil .nil) .nil) (.node (some 401)
  (.node (some 643) .nil .nil) .nil)) (.node (some 499) (.node (some 293) (.node (some 415) .nil
  .nil) .nil) (.node (some 41) (.node (some 431) .nil .nil) .nil))))) (.node (some 349) (.node
  (some 477) (.node (some 352) (.node (some 460) (.node (some 287) (.node (some 368) .nil .nil)
  (.node (some 623) .nil .nil)) (.node (some 485) (.node (some 0) .nil .nil) .nil)) (.node (some
  1) (.node (some 354) (.node (some 499) .nil .nil) .nil) (.node (some 253) (.node (some 111)
  .nil .nil) .nil))) (.node (some 132) (.node (some 304) (.node (some 0) (.node (some 243) .nil
  .nil) .nil) (.node (some 337) (.node (some 579) .nil .nil) .nil)) (.node (some 435) (.node
  (some 1) (.node (some 351) .nil .nil) .nil) (.node (some 509) (.node (some 367) .nil .nil)
  .nil)))) (.node (some 154) (.node (some 480) (.node (some 697) (.node (some 415) (.node (some
  496) .nil .nil) .nil) (.node (some 137) (.node (some 150) .nil .nil) .nil)) (.node (some 307)
  (.node (some 482) (.node (some 151) .nil .nil) .nil) (.node (some 381) (.node (some 239) .nil
  .nil) .nil))) (.node (some 332) (.node (some 432) (.node (some 1) (.node (some 371) .nil .nil)
  .nil) (.node (some 465) (.node (some 38) .nil .nil) .nil)) (.node (some 1) (.node (some 357)
  (.node (some 479) .nil .nil) .nil) (.node (some 240) (.node (some 495) .nil .nil) .nil))))))
  (.node (some 253) (.node (some 317) (.node (some 445) (.node (some 320) (.node (some 428)
  (.node (some 255) (.node (some 336) .nil .nil) (.node (some 591) .nil .nil)) (.node (some 453)
  (.node (some 37) .nil .nil) .nil)) (.node (some 539) (.node (some 322) (.node (some 467) .nil
  .nil) .nil) (.node (some 45) (.node (some 79) .nil .nil) .nil))) (.node (some 697) (.node
  (some 272) (.node (some 511) (.node (some 141) .nil .nil) .nil) (.node (some 305) (.node (some
  547) .nil .nil) .nil)) (.node (some 403) (.node (some 1) (.node (some 319) .nil .nil) .nil)
  (.node (some 477) (.node (some 335) .nil .nil) .nil)))) (.node (some 1) (.node (some 448)
  (.node (some 40) (.node (some 383) (.node (some 464) .nil .nil) .nil) (.node (some 1) (.node
  (some 1) .nil .nil) .nil)) (.node (some 275) (.node (some 450) (.node (some 43) .nil .nil)
  .nil) (.node (some 349) (.node (some 207) .nil .nil) .nil))) (.node (some 300) (.node (some
  400) (.node (some 129) (.node (some 339) .nil .nil) .nil) (.node (some 433) (.node (some 675)
  .nil .nil) .nil)) (.node (some 0) (.node (some 325) (.node (some 447) .nil .nil) .nil) (.node
  (some 41) (.node (some 463) .nil .nil) .nil))))) (.node (some 381) (.node (some 509) (.node
  (some 384) (.node (some 492) (.node (some 319) (.node (some 400) .nil .nil) (.node (some 655)
  .nil .nil)) (.node (some 517) (.node (some 54) .nil .nil) .nil)) (.node (some 141) (.node
  (some 386) (.node (some 0) .nil .nil) .nil) (.node (some 285) (.node (some 143) .nil .nil)
  .nil))) (.node (some 236) (.node (some 336) (.node (some 117) (.node (some 275) .nil .nil)
  .nil) (.node (some 369) (.node (some 611) .nil .nil) .nil)) (.node (some 467) (.node (some
  261) (.node (some 383) .nil .nil) .nil) (.node (some 37) (.node (some 399) .nil .nil) .nil))))
  (.node (some 256) (.node (some 512) (.node (some 143) (.node (some 447) (.node (some 539) .nil
  .nil) .nil) (.node (some 241) (.node (some 148) .nil .nil) .nil)) (.node (some 339) (.node
  (some 514) (.node (some 255) .nil .nil) .nil) (.node (some 413) (.node (some 271) .nil .nil)
  .nil))) (.node (some 364) (.node (some 464) (.node (some 258) (.node (some 403) .nil .nil)
  .nil) (.node (some 497) (.node (some 15) .nil .nil) .nil)) (.node (some 43) (.node (some 389)
  (.node (some 511) .nil .nil) .nil) (.node (some 272) (.node (some 527) .nil .nil) .nil)))))))
  (.node (some 141) (.node (some 237) (.node (some 301) (.node (some 429) (.node (some 304)
  (.node (some 412) (.node (some 239) (.node (some 320) .nil .nil) (.node (some 575) .nil .nil))
  (.node (some 438) (.node (some 42) .nil .nil) .nil)) (.node (some 512) (.node (some 316)
  (.node (some 451) .nil .nil) .nil) (.node (some 1) (.node (some 63) .nil .nil) .nil))) (.node
  (some 0) (.node (some 256) (.node (some 495) (.node (some 1) .nil .nil) .nil) (.node (some
  289) (.node (some 13) .nil .nil) .nil)) (.node (some 387) (.node (some 158) (.node (some 303)
  .nil .nil) .nil) (.node (some 461) (.node (some 319) .nil .nil) .nil)))) (.node (some 1)
  (.node (some 432) (.node (some 539) (.node (some 367) (.node (some 448) .nil .nil) .nil)
  (.node (some 1) (.node (some 35) .nil .nil) .nil)) (.node (some 259) (.node (some 434) (.node
  (some 1) .nil .nil) .nil) (.node (some 333) (.node (some 191) .nil .nil) .nil))) (.node (some
  284) (.node (some 384) (.node (some 34) (.node (some 323) .nil .nil) .nil) (.node (some 417)
  (.node (some 659) .nil .nil) .nil)) (.node (some 515) (.node (some 309) (.node (some 431) .nil
  .nil) .nil) (.node (some 27) (.node (some 447) .nil .nil) .nil))))) (.node (some 365) (.node
  (some 493) (.node (some 368) (.node (some 476) (.node (some 303) (.node (some 384) .nil .nil)
  (.node (some 639) .nil .nil)) (.node (some 501) (.node (some 43) .nil .nil) .nil)) (.node
  (some 1) (.node (some 370) (.node (some 515) .nil .nil) .nil) (.node (some 269) (.node (some
  127) .nil .nil) .nil))) (.node (some 148) (.node (some 320) (.node (some 43) (.node (some 259)
  .nil .nil) .nil) (.node (some 353) (.node (some 595) .nil .nil) .nil)) (.node (some 451)
  (.node (some 245) (.node (some 367) .nil .nil) .nil) (.node (some 524) (.node (some 383) .nil
  .nil) .nil)))) (.node (some 240) (.node (some 496) (.node (some 1) (.node (some 431) (.node
  (some 512) .nil .nil) .nil) (.node (some 153) (.node (some 132) .nil .nil) .nil)) (.node (some
  323) (.node (some 498) (.node (some 239) .nil .nil) .nil) (.node (some 397) (.node (some 255)
  .nil .nil) .nil))) (.node (some 348) (.node (some 448) (.node (some 242) (.node (some 387)
  .nil .nil) .nil) (.node (some 481) (.node (some 1) .nil .nil) .nil)) (.node (some 1) (.node
  (some 373) (.node (some 495) .nil .nil) .nil) (.node (some 256) (.node (some 511) .nil .nil)
  .nil)))))) (.node (some 269) (.node (some 333) (.node (some 461) (.node (some 336) (.node
  (some 444) (.node (some 271) (.node (some 352) .nil .nil) (.node (some 607) .nil .nil)) (.node
  (some 469) (.node (some 1) .nil .nil) .nil)) (.node (some 126) (.node (some 338) (.node (some
  483) .nil .nil) .nil) (.node (some 237) (.node (some 95) .nil .nil) .nil))) (.node (some 40)
  (.node (some 288) (.node (some 526) (.node (some 697) .nil .nil) .nil) (.node (some 321)
  (.node (some 563) .nil .nil) .nil)) (.node (some 419) (.node (some 143) (.node (some 335) .nil
  .nil) .nil) (.node (some 493) (.node (some 351) .nil .nil) .nil)))) (.node (some 138) (.node
  (some 464) (.node (some 1) (.node (some 399) (.node (some 480) .nil .nil) .nil) (.node (some
  45) (.node (some 134) .nil .nil) .nil)) (.node (some 291) (.node (some 466) (.node (some 135)
  .nil .nil) .nil) (.node (some 365) (.node (some 223) .nil .nil) .nil))) (.node (some 316)
  (.node (some 416) (.node (some 145) (.node (some 355) .nil .nil) .nil) (.node (some 449)
  (.node (some 691) .nil .nil) .nil)) (.node (some 125) (.node (some 341) (.node (some 463) .nil
  .nil) .nil) (.node (some 1) (.node (some 479) .nil .nil) .nil))))) (.node (some 397) (.node
  (some 524) (.node (some 400) (.node (some 508) (.node (some 335) (.node (some 416) .nil .nil)
  (.node (some 671) .nil .nil)) (.node (some 1) (.node (some 70) .nil .nil) .nil)) (.node (some
  697) (.node (some 402) (.node (some 125) .nil .nil) .nil) (.node (some 301) (.node (some 159)
  .nil .nil) .nil))) (.node (some 252) (.node (some 352) (.node (some 111) (.node (some 291)
  .nil .nil) .nil) (.node (some 385) (.node (some 627) .nil .nil) .nil)) (.node (some 483)
  (.node (some 277) (.node (some 399) .nil .nil) .nil) (.node (some 14) (.node (some 415) .nil
  .nil) .nil)))) (.node (some 272) (.node (some 539) (.node (some 1) (.node (some 463) (.node
  (some 126) .nil .nil) .nil) (.node (some 257) (.node (some 1) .nil .nil) .nil)) (.node (some
  355) (.node (some 697) (.node (some 271) .nil .nil) .nil) (.node (some 429) (.node (some 287)
  .nil .nil) .nil))) (.node (some 380) (.node (some 480) (.node (some 274) (.node (some 419)
  .nil .nil) .nil) (.node (some 513) (.node (some 31) .nil .nil) .nil)) (.node (some 135) (.node
  (some 406) (.node (some 526) .nil .nil) .nil) (.node (some 288) (.node (some 543) .nil .nil)
  .nil)))))))))) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some 109) (.node (some
  146) (.node (some 275) (.node (some 403) (.node (some 278) (.node (some 386) (.node (some 141)
  (.node (some 294) .nil .nil) (.node (some 549) .nil .nil)) (.node (some 411) (.node (some 532)
  .nil .nil) .nil)) (.node (some 486) (.node (some 280) (.node (some 425) .nil .nil) .nil)
  (.node (some 519) (.node (some 37) .nil .nil) .nil))) (.node (some 1) (.node (some 1) (.node
  (some 469) (.node (some 110) .nil .nil) .nil) (.node (some 263) (.node (some 1) .nil .nil)
  .nil)) (.node (some 361) (.node (some 118) (.node (some 277) .nil .nil) .nil) (.node (some
  435) (.node (some 293) .nil .nil) .nil)))) (.node (some 0) (.node (some 406) (.node (some 514)
  (.node (some 341) (.node (some 422) .nil .nil) (.node (some 677) .nil .nil)) (.node (some 117)
  (.node (some 76) .nil .nil) .nil)) (.node (some 233) (.node (some 408) (.node (some 109) .nil
  .nil) .nil) (.node (some 307) (.node (some 165) .nil .nil) .nil))) (.node (some 258) (.node
  (some 359) (.node (some 1) (.node (some 297) .nil .nil) .nil) (.node (some 391) (.node (some
  633) .nil .nil) .nil)) (.node (some 489) (.node (some 283) (.node (some 406) .nil .nil) .nil)
  (.node (some 0) (.node (some 421) .nil .nil) .nil))))) (.node (some 339) (.node (some 467)
  (.node (some 343) (.node (some 450) (.node (some 277) (.node (some 359) .nil .nil) (.node
  (some 613) .nil .nil)) (.node (some 475) (.node (some 38) .nil .nil) .nil)) (.node (some 110)
  (.node (some 344) (.node (some 489) .nil .nil) .nil) (.node (some 243) (.node (some 101) .nil
  .nil) .nil))) (.node (some 46) (.node (some 294) (.node (some 532) (.node (some 233) .nil
  .nil) .nil) (.node (some 327) (.node (some 569) .nil .nil) .nil)) (.node (some 425) (.node
  (some 149) (.node (some 341) .nil .nil) .nil) (.node (some 499) (.node (some 357) .nil .nil)
  .nil)))) (.node (some 144) (.node (some 470) (.node (some 118) (.node (some 406) (.node (some
  486) .nil .nil) .nil) (.node (some 1) (.node (some 141) .nil .nil) .nil)) (.node (some 297)
  (.node (some 472) (.node (some 141) .nil .nil) .nil) (.node (some 371) (.node (some 229) .nil
  .nil) .nil))) (.node (some 322) (.node (some 422) (.node (some 151) (.node (some 361) .nil
  .nil) .nil) (.node (some 455) (.node (some 697) .nil .nil) .nil)) (.node (some 109) (.node
  (some 347) (.node (some 469) .nil .nil) .nil) (.node (some 1) (.node (some 485) .nil .nil)
  .nil)))))) (.node (some 243) (.node (some 307) (.node (some 435) (.node (some 310) (.node
  (some 418) (.node (some 245) (.node (some 326) .nil .nil) (.node (some 581) .nil .nil)) (.node
  (some 443) (.node (some 0) .nil .nil) .nil)) (.node (some 518) (.node (some 312) (.node (some
  457) .nil .nil) .nil) (.node (some 35) (.node (some 69) .nil .nil) .nil))) (.node (some 1)
  (.node (some 262) (.node (some 501) (.node (some 131) .nil .nil) .nil) (.node (some 295)
  (.node (some 697) .nil .nil) .nil)) (.node (some 393) (.node (some 164) (.node (some 309) .nil
  .nil) .nil) (.node (some 467) (.node (some 325) .nil .nil) .nil)))) (.node (some 159) (.node
  (some 438) (.node (some 1) (.node (some 373) (.node (some 454) .nil .nil) .nil) (.node (some
  162) (.node (some 41) .nil .nil) .nil)) (.node (some 265) (.node (some 440) (.node (some 33)
  .nil .nil) .nil) (.node (some 339) (.node (some 197) .nil .nil) .nil))) (.node (some 290)
  (.node (some 390) (.node (some 40) (.node (some 330) .nil .nil) .nil) (.node (some 423) (.node
  (some 665) .nil .nil) .nil)) (.node (some 521) (.node (some 315) (.node (some 438) .nil .nil)
  .nil) (.node (some 0) (.node (some 453) .nil .nil) .nil))))) (.node (some 371) (.node (some
  499) (.node (some 374) (.node (some 482) (.node (some 309) (.node (some 390) .nil .nil) (.node
  (some 645) .nil .nil)) (.node (some 507) (.node (some 1) .nil .nil) .nil)) (.node (some 131)
  (.node (some 376) (.node (some 521) .nil .nil) .nil) (.node (some 275) (.node (some 133) .nil
  .nil) .nil))) (.node (some 154) (.node (some 326) (.node (some 1) (.node (some 265) .nil .nil)
  .nil) (.node (some 359) (.node (some 601) .nil .nil) .nil)) (.node (some 457) (.node (some
  251) (.node (some 373) .nil .nil) .nil) (.node (some 0) (.node (some 389) .nil .nil) .nil))))
  (.node (some 246) (.node (some 503) (.node (some 133) (.node (some 438) (.node (some 518) .nil
  .nil) .nil) (.node (some 1) (.node (some 138) .nil .nil) .nil)) (.node (some 330) (.node (some
  504) (.node (some 245) .nil .nil) .nil) (.node (some 403) (.node (some 261) .nil .nil) .nil)))
  (.node (some 354) (.node (some 454) (.node (some 248) (.node (some 393) .nil .nil) .nil)
  (.node (some 487) (.node (some 5) .nil .nil) .nil)) (.node (some 33) (.node (some 379) (.node
  (some 501) .nil .nil) .nil) (.node (some 262) (.node (some 517) .nil .nil) .nil))))))) (.node
  (some 130) (.node (some 1) (.node (some 291) (.node (some 419) (.node (some 294) (.node (some
  402) (.node (some 697) (.node (some 310) .nil .nil) (.node (some 565) .nil .nil)) (.node (some
  427) (.node (some 1) .nil .nil) .nil)) (.node (some 503) (.node (some 296) (.node (some 441)
  .nil .nil) .nil) (.node (some 534) (.node (some 53) .nil .nil) .nil))) (.node (some 697)
  (.node (some 246) (.node (some 485) (.node (some 162) .nil .nil) .nil) (.node (some 279)
  (.node (some 25) .nil .nil) .nil)) (.node (some 377) (.node (some 112) (.node (some 293) .nil
  .nil) .nil) (.node (some 451) (.node (some 309) .nil .nil) .nil)))) (.node (some 0) (.node
  (some 422) (.node (some 529) (.node (some 357) (.node (some 438) .nil .nil) (.node (some 693)
  .nil .nil)) (.node (some 111) (.node (some 92) .nil .nil) .nil)) (.node (some 249) (.node
  (some 424) (.node (some 160) .nil .nil) .nil) (.node (some 323) (.node (some 181) .nil .nil)
  .nil))) (.node (some 274) (.node (some 374) (.node (some 1) (.node (some 313) .nil .nil) .nil)
  (.node (some 407) (.node (some 649) .nil .nil) .nil)) (.node (some 505) (.node (some 299)
  (.node (some 421) .nil .nil) .nil) (.node (some 697) (.node (some 438) .nil .nil) .nil)))))
  (.node (some 355) (.node (some 483) (.node (some 359) (.node (some 466) (.node (some 293)
  (.node (some 374) .nil .nil) (.node (some 629) .nil .nil)) (.node (some 491) (.node (some 33)
  .nil .nil) .nil)) (.node (some 162) (.node (some 360) (.node (some 505) .nil .nil) .nil)
  (.node (some 259) (.node (some 117) .nil .nil) .nil))) (.node (some 138) (.node (some 310)
  (.node (some 33) (.node (some 249) .nil .nil) .nil) (.node (some 343) (.node (some 585) .nil
  .nil) .nil)) (.node (some 441) (.node (some 235) (.node (some 357) .nil .nil) .nil) (.node
  (some 515) (.node (some 373) .nil .nil) .nil)))) (.node (some 1) (.node (some 486) (.node
  (some 112) (.node (some 421) (.node (some 503) .nil .nil) .nil) (.node (some 143) (.node (some
  156) .nil .nil) .nil)) (.node (some 313) (.node (some 488) (.node (some 697) .nil .nil) .nil)
  (.node (some 387) (.node (some 245) .nil .nil) .nil))) (.node (some 338) (.node (some 438)
  (.node (some 1) (.node (some 377) .nil .nil) .nil) (.node (some 471) (.node (some 44) .nil
  .nil) .nil)) (.node (some 160) (.node (some 364) (.node (some 485) .nil .nil) .nil) (.node
  (some 246) (.node (some 501) .nil .nil) .nil)))))) (.node (some 259) (.node (some 323) (.node
  (some 451) (.node (some 326) (.node (some 434) (.node (some 261) (.node (some 343) .nil .nil)
  (.node (some 597) .nil .nil)) (.node (some 459) (.node (some 43) .nil .nil) .nil)) (.node
  (some 116) (.node (some 328) (.node (some 473) .nil .nil) .nil) (.node (some 1) (.node (some
  85) .nil .nil) .nil))) (.node (some 1) (.node (some 278) (.node (some 517) (.node (some 147)
  .nil .nil) .nil) (.node (some 311) (.node (some 553) .nil .nil) .nil)) (.node (some 409)
  (.node (some 133) (.node (some 325) .nil .nil) .nil) (.node (some 483) (.node (some 341) .nil
  .nil) .nil)))) (.node (some 1) (.node (some 454) (.node (some 46) (.node (some 389) (.node
  (some 470) .nil .nil) .nil) (.node (some 35) (.node (some 113) .nil .nil) .nil)) (.node (some
  281) (.node (some 456) (.node (some 1) .nil .nil) .nil) (.node (some 355) (.node (some 213)
  .nil .nil) .nil))) (.node (some 316) (.node (some 406) (.node (some 135) (.node (some 345)
  .nil .nil) .nil) (.node (some 439) (.node (some 681) .nil .nil) .nil)) (.node (some 1) (.node
  (some 331) (.node (some 453) .nil .nil) .nil) (.node (some 697) (.node (some 469) .nil .nil)
  .nil))))) (.node (some 387) (.node (some 515) (.node (some 390) (.node (some 498) (.node (some
  325) (.node (some 406) .nil .nil) (.node (some 661) .nil .nil)) (.node (some 523) (.node (some
  61) .nil .nil) .nil)) (.node (some 147) (.node (some 392) (.node (some 1) .nil .nil) .nil)
  (.node (some 291) (.node (some 149) .nil .nil) .nil))) (.node (some 242) (.node (some 343)
  (.node (some 123) (.node (some 281) .nil .nil) .nil) (.node (some 375) (.node (some 617) .nil
  .nil) .nil)) (.node (some 473) (.node (some 267) (.node (some 389) .nil .nil) .nil) (.node
  (some 43) (.node (some 406) .nil .nil) .nil)))) (.node (some 262) (.node (some 518) (.node
  (some 149) (.node (some 453) (.node (some 116) .nil .nil) .nil) (.node (some 247) (.node (some
  154) .nil .nil) .nil)) (.node (some 345) (.node (some 520) (.node (some 261) .nil .nil) .nil)
  (.node (some 419) (.node (some 277) .nil .nil) .nil))) (.node (some 370) (.node (some 470)
  (.node (some 264) (.node (some 409) .nil .nil) .nil) (.node (some 503) (.node (some 21) .nil
  .nil) .nil)) (.node (some 1) (.node (some 395) (.node (some 517) .nil .nil) .nil) (.node (some
  278) (.node (some 533) .nil .nil) .nil)))))))) (.node (some 123) (.node (some 1) (.node (some
  154) (.node (some 283) (.node (some 411) (.node (some 286) (.node (some 394) (.node (some 149)
  (.node (some 316) .nil .nil) (.node (some 557) .nil .nil)) (.node (some 419) (.node (some 540)
  .nil .nil) .nil)) (.node (some 494) (.node (some 288) (.node (some 433) .nil .nil) .nil)
  (.node (some 526) (.node (some 45) .nil .nil) .nil))) (.node (some 120) (.node (some 238)
  (.node (some 477) (.node (some 1) .nil .nil) .nil) (.node (some 271) (.node (some 1) .nil
  .nil) .nil)) (.node (some 369) (.node (some 126) (.node (some 285) .nil .nil) .nil) (.node
  (some 443) (.node (some 301) .nil .nil) .nil)))) (.node (some 121) (.node (some 414) (.node
  (some 522) (.node (some 349) (.node (some 430) .nil .nil) (.node (some 685) .nil .nil)) (.node
  (some 125) (.node (some 84) .nil .nil) .nil)) (.node (some 241) (.node (some 416) (.node (some
  1) .nil .nil) .nil) (.node (some 315) (.node (some 173) .nil .nil) .nil))) (.node (some 266)
  (.node (some 366) (.node (some 161) (.node (some 305) .nil .nil) .nil) (.node (some 399)
  (.node (some 641) .nil .nil) .nil)) (.node (some 497) (.node (some 291) (.node (some 413) .nil
  .nil) .nil) (.node (some 39) (.node (some 429) .nil .nil) .nil))))) (.node (some 347) (.node
  (some 475) (.node (some 350) (.node (some 458) (.node (some 285) (.node (some 366) .nil .nil)
  (.node (some 621) .nil .nil)) (.node (some 483) (.node (some 46) .nil .nil) .nil)) (.node
  (some 1) (.node (some 352) (.node (some 497) .nil .nil) .nil) (.node (some 251) (.node (some
  109) .nil .nil) .nil))) (.node (some 130) (.node (some 316) (.node (some 540) (.node (some
  241) .nil .nil) .nil) (.node (some 335) (.node (some 577) .nil .nil) .nil)) (.node (some 433)
  (.node (some 697) (.node (some 349) .nil .nil) .nil) (.node (some 507) (.node (some 365) .nil
  .nil) .nil)))) (.node (some 152) (.node (some 478) (.node (some 126) (.node (some 413) (.node
  (some 494) .nil .nil) .nil) (.node (some 135) (.node (some 148) .nil .nil) .nil)) (.node (some
  305) (.node (some 480) (.node (some 149) .nil .nil) .nil) (.node (some 379) (.node (some 237)
  .nil .nil) .nil))) (.node (some 330) (.node (some 430) (.node (some 1) (.node (some 369) .nil
  .nil) .nil) (.node (some 463) (.node (some 36) .nil .nil) .nil)) (.node (some 1) (.node (some
  355) (.node (some 477) .nil .nil) .nil) (.node (some 238) (.node (some 493) .nil .nil)
  .nil)))))) (.node (some 251) (.node (some 315) (.node (some 443) (.node (some 318) (.node
  (some 426) (.node (some 253) (.node (some 334) .nil .nil) (.node (some 589) .nil .nil)) (.node
  (some 451) (.node (some 35) .nil .nil) .nil)) (.node (some 537) (.node (some 320) (.node (some
  465) .nil .nil) .nil) (.node (some 43) (.node (some 77) .nil .nil) .nil))) (.node (some 165)
  (.node (some 270) (.node (some 509) (.node (some 139) .nil .nil) .nil) (.node (some 303)
  (.node (some 545) .nil .nil) .nil)) (.node (some 401) (.node (some 1) (.node (some 317) .nil
  .nil) .nil) (.node (some 475) (.node (some 333) .nil .nil) .nil)))) (.node (some 697) (.node
  (some 446) (.node (some 38) (.node (some 381) (.node (some 463) .nil .nil) .nil) (.node (some
  1) (.node (some 1) .nil .nil) .nil)) (.node (some 273) (.node (some 448) (.node (some 41) .nil
  .nil) .nil) (.node (some 347) (.node (some 205) .nil .nil) .nil))) (.node (some 298) (.node
  (some 398) (.node (some 0) (.node (some 337) .nil .nil) .nil) (.node (some 431) (.node (some
  673) .nil .nil) .nil)) (.node (some 540) (.node (some 323) (.node (some 445) .nil .nil) .nil)
  (.node (some 39) (.node (some 461) .nil .nil) .nil))))) (.node (some 379) (.node (some 507)
  (.node (some 382) (.node (some 490) (.node (some 317) (.node (some 398) .nil .nil) (.node
  (some 653) .nil .nil)) (.node (some 515) (.node (some 52) .nil .nil) .nil)) (.node (some 139)
  (.node (some 384) (.node (some 540) .nil .nil) .nil) (.node (some 283) (.node (some 141) .nil
  .nil) .nil))) (.node (some 234) (.node (some 334) (.node (some 1) (.node (some 273) .nil .nil)
  .nil) (.node (some 367) (.node (some 609) .nil .nil) .nil)) (.node (some 465) (.node (some
  259) (.node (some 381) .nil .nil) .nil) (.node (some 35) (.node (some 397) .nil .nil) .nil))))
  (.node (some 254) (.node (some 510) (.node (some 141) (.node (some 445) (.node (some 537) .nil
  .nil) .nil) (.node (some 239) (.node (some 146) .nil .nil) .nil)) (.node (some 337) (.node
  (some 512) (.node (some 253) .nil .nil) .nil) (.node (some 411) (.node (some 269) .nil .nil)
  .nil))) (.node (some 362) (.node (some 463) (.node (some 256) (.node (some 401) .nil .nil)
  .nil) (.node (some 495) (.node (some 13) .nil .nil) .nil)) (.node (some 41) (.node (some 387)
  (.node (some 509) .nil .nil) .nil) (.node (some 270) (.node (some 525) .nil .nil) .nil)))))))
  (.node (some 138) (.node (some 235) (.node (some 299) (.node (some 427) (.node (some 316)
  (.node (some 410) (.node (some 237) (.node (some 318) .nil .nil) (.node (some 573) .nil .nil))
  (.node (some 435) (.node (some 40) .nil .nil) .nil)) (.node (some 510) (.node (some 304)
  (.node (some 449) .nil .nil) .nil) (.node (some 0) (.node (some 61) .nil .nil) .nil))) (.node
  (some 114) (.node (some 254) (.node (some 493) (.node (some 1) .nil .nil) .nil) (.node (some
  287) (.node (some 0) .nil .nil) .nil)) (.node (some 385) (.node (some 1) (.node (some 301)
  .nil .nil) .nil) (.node (some 459) (.node (some 317) .nil .nil) .nil)))) (.node (some 697)
  (.node (some 430) (.node (some 537) (.node (some 365) (.node (some 446) .nil .nil) .nil)
  (.node (some 1) (.node (some 33) .nil .nil) .nil)) (.node (some 257) (.node (some 432) (.node
  (some 0) .nil .nil) .nil) (.node (some 331) (.node (some 189) .nil .nil) .nil))) (.node (some
  282) (.node (some 382) (.node (some 1) (.node (some 321) .nil .nil) .nil) (.node (some 415)
  (.node (some 657) .nil .nil) .nil)) (.node (some 513) (.node (some 307) (.node (some 429) .nil
  .nil) .nil) (.node (some 25) (.node (some 445) .nil .nil) .nil))))) (.node (some 364) (.node
  (some 491) (.node (some 366) (.node (some 474) (.node (some 301) (.node (some 382) .nil .nil)
  (.node (some 638) .nil .nil)) (.node (some 499) (.node (some 41) .nil .nil) .nil)) (.node
  (some 1) (.node (some 368) (.node (some 513) .nil .nil) .nil) (.node (some 267) (.node (some
  125) .nil .nil) .nil))) (.node (some 146) (.node (some 318) (.node (some 41) (.node (some 257)
  .nil .nil) .nil) (.node (some 351) (.node (some 593) .nil .nil) .nil)) (.node (some 449)
  (.node (some 243) (.node (some 365) .nil .nil) .nil) (.node (some 523) (.node (some 381) .nil
  .nil) .nil)))) (.node (some 238) (.node (some 494) (.node (some 1) (.node (some 429) (.node
  (some 510) .nil .nil) .nil) (.node (some 151) (.node (some 130) .nil .nil) .nil)) (.node (some
  321) (.node (some 496) (.node (some 237) .nil .nil) .nil) (.node (some 395) (.node (some 253)
  .nil .nil) .nil))) (.node (some 346) (.node (some 446) (.node (some 240) (.node (some 385)
  .nil .nil) .nil) (.node (some 479) (.node (some 1) .nil .nil) .nil)) (.node (some 0) (.node
  (some 371) (.node (some 493) .nil .nil) .nil) (.node (some 254) (.node (some 509) .nil .nil)
  .nil)))))) (.node (some 267) (.node (some 331) (.node (some 459) (.node (some 334) (.node
  (some 442) (.node (some 269) (.node (some 350) .nil .nil) (.node (some 605) .nil .nil)) (.node
  (some 467) (.node (some 1) .nil .nil) .nil)) (.node (some 124) (.node (some 336) (.node (some
  481) .nil .nil) .nil) (.node (some 235) (.node (some 93) .nil .nil) .nil))) (.node (some 38)
  (.node (some 286) (.node (some 524) (.node (some 155) .nil .nil) .nil) (.node (some 319)
  (.node (some 561) .nil .nil) .nil)) (.node (some 417) (.node (some 141) (.node (some 333) .nil
  .nil) .nil) (.node (some 491) (.node (some 349) .nil .nil) .nil)))) (.node (some 136) (.node
  (some 463) (.node (some 1) (.node (some 397) (.node (some 478) .nil .nil) .nil) (.node (some
  43) (.node (some 132) .nil .nil) .nil)) (.node (some 289) (.node (some 464) (.node (some 133)
  .nil .nil) .nil) (.node (some 364) (.node (some 221) .nil .nil) .nil))) (.node (some 314)
  (.node (some 414) (.node (some 143) (.node (some 353) .nil .nil) .nil) (.node (some 447)
  (.node (some 689) .nil .nil) .nil)) (.node (some 123) (.node (some 339) (.node (some 461) .nil
  .nil) .nil) (.node (some 1) (.node (some 477) .nil .nil) .nil))))) (.node (some 395) (.node
  (some 523) (.node (some 398) (.node (some 506) (.node (some 333) (.node (some 414) .nil .nil)
  (.node (some 669) .nil .nil)) (.node (some 0) (.node (some 68) .nil .nil) .nil)) (.node (some
  155) (.node (some 400) (.node (some 123) .nil .nil) .nil) (.node (some 299) (.node (some 157)
  .nil .nil) .nil))) (.node (some 250) (.node (some 350) (.node (some 109) (.node (some 289)
  .nil .nil) .nil) (.node (some 383) (.node (some 625) .nil .nil) .nil)) (.node (some 481)
  (.node (some 275) (.node (some 397) .nil .nil) .nil) (.node (some 1) (.node (some 413) .nil
  .nil) .nil)))) (.node (some 270) (.node (some 537) (.node (some 697) (.node (some 461) (.node
  (some 124) .nil .nil) .nil) (.node (some 255) (.node (some 1) .nil .nil) .nil)) (.node (some
  353) (.node (some 539) (.node (some 269) .nil .nil) .nil) (.node (some 427) (.node (some 285)
  .nil .nil) .nil))) (.node (some 378) (.node (some 478) (.node (some 272) (.node (some 417)
  .nil .nil) .nil) (.node (some 511) (.node (some 29) .nil .nil) .nil)) (.node (some 133) (.node
  (some 403) (.node (some 524) .nil .nil) .nil) (.node (some 286) (.node (some 541) .nil .nil)
  .nil))))))))) (.node (some 1) (.node (some 119) (.node (some 113) (.node (some 150) (.node
  (some 279) (.node (some 407) (.node (some 282) (.node (some 390) (.node (some 145) (.node
  (some 298) .nil .nil) (.node (some 553) .nil .nil)) (.node (some 415) (.node (some 536) .nil
  .nil) .nil)) (.node (some 490) (.node (some 284) (.node (some 429) .nil .nil) .nil) (.node
  (some 523) (.node (some 41) .nil .nil) .nil))) (.node (some 116) (.node (some 234) (.node
  (some 473) (.node (some 114) .nil .nil) .nil) (.node (some 267) (.node (some 1) .nil .nil)
  .nil)) (.node (some 365) (.node (some 122) (.node (some 281) .nil .nil) .nil) (.node (some
  439) (.node (some 297) .nil .nil) .nil)))) (.node (some 117) (.node (some 410) (.node (some
  518) (.node (some 345) (.node (some 426) .nil .nil) (.node (some 681) .nil .nil)) (.node (some
  121) (.node (some 80) .nil .nil) .nil)) (.node (some 237) (.node (some 412) (.node (some 113)
  .nil .nil) .nil) (.node (some 311) (.node (some 169) .nil .nil) .nil))) (.node (some 262)
  (.node (some 362) (.node (some 1) (.node (some 301) .nil .nil) .nil) (.node (some 395) (.node
  (some 638) .nil .nil) .nil)) (.node (some 493) (.node (some 287) (.node (some 409) .nil .nil)
  .nil) (.node (some 35) (.node (some 425) .nil .nil) .nil))))) (.node (some 343) (.node (some
  471) (.node (some 346) (.node (some 454) (.node (some 281) (.node (some 362) .nil .nil) (.node
  (some 617) .nil .nil)) (.node (some 479) (.node (some 42) .nil .nil) .nil)) (.node (some 114)
  (.node (some 348) (.node (some 493) .nil .nil) .nil) (.node (some 247) (.node (some 105) .nil
  .nil) .nil))) (.node (some 1) (.node (some 298) (.node (some 536) (.node (some 237) .nil .nil)
  .nil) (.node (some 331) (.node (some 573) .nil .nil) .nil)) (.node (some 429) (.node (some
  153) (.node (some 345) .nil .nil) .nil) (.node (some 503) (.node (some 361) .nil .nil)
  .nil)))) (.node (some 148) (.node (some 474) (.node (some 122) (.node (some 409) (.node (some
  490) .nil .nil) .nil) (.node (some 131) (.node (some 144) .nil .nil) .nil)) (.node (some 301)
  (.node (some 476) (.node (some 145) .nil .nil) .nil) (.node (some 375) (.node (some 233) .nil
  .nil) .nil))) (.node (some 326) (.node (some 426) (.node (some 155) (.node (some 365) .nil
  .nil) .nil) (.node (some 459) (.node (some 1) .nil .nil) .nil)) (.node (some 113) (.node (some
  351) (.node (some 473) .nil .nil) .nil) (.node (some 234) (.node (some 489) .nil .nil)
  .nil)))))) (.node (some 247) (.node (some 311) (.node (some 439) (.node (some 314) (.node
  (some 422) (.node (some 249) (.node (some 330) .nil .nil) (.node (some 585) .nil .nil)) (.node
  (some 447) (.node (some 1) .nil .nil) .nil)) (.node (some 522) (.node (some 316) (.node (some
  461) .nil .nil) .nil) (.node (some 39) (.node (some 74) .nil .nil) .nil))) (.node (some 161)
  (.node (some 266) (.node (some 505) (.node (some 135) .nil .nil) .nil) (.node (some 299)
  (.node (some 541) .nil .nil) .nil)) (.node (some 397) (.node (some 0) (.node (some 313) .nil
  .nil) .nil) (.node (some 471) (.node (some 330) .nil .nil) .nil)))) (.node (some 163) (.node
  (some 442) (.node (some 34) (.node (some 377) (.node (some 458) .nil .nil) .nil) (.node (some
  166) (.node (some 45) .nil .nil) .nil)) (.node (some 269) (.node (some 444) (.node (some 37)
  .nil .nil) .nil) (.node (some 343) (.node (some 201) .nil .nil) .nil))) (.node (some 294)
  (.node (some 394) (.node (some 44) (.node (some 333) .nil .nil) .nil) (.node (some 427) (.node
  (some 669) .nil .nil) .nil)) (.node (some 524) (.node (some 319) (.node (some 441) .nil .nil)
  .nil) (.node (some 35) (.node (some 457) .nil .nil) .nil))))) (.node (some 375) (.node (some
  503) (.node (some 378) (.node (some 486) (.node (some 313) (.node (some 394) .nil .nil) (.node
  (some 649) .nil .nil)) (.node (some 511) (.node (some 48) .nil .nil) .nil)) (.node (some 135)
  (.node (some 380) (.node (some 524) .nil .nil) .nil) (.node (some 279) (.node (some 137) .nil
  .nil) .nil))) (.node (some 0) (.node (some 330) (.node (some 1) (.node (some 269) .nil .nil)
  .nil) (.node (some 364) (.node (some 605) .nil .nil) .nil)) (.node (some 461) (.node (some
  255) (.node (some 377) .nil .nil) .nil) (.node (some 1) (.node (some 393) .nil .nil) .nil))))
  (.node (some 250) (.node (some 506) (.node (some 137) (.node (some 441) (.node (some 522) .nil
  .nil) .nil) (.node (some 235) (.node (some 142) .nil .nil) .nil)) (.node (some 333) (.node
  (some 508) (.node (some 249) .nil .nil) .nil) (.node (some 407) (.node (some 265) .nil .nil)
  .nil))) (.node (some 359) (.node (some 458) (.node (some 252) (.node (some 397) .nil .nil)
  .nil) (.node (some 491) (.node (some 9) .nil .nil) .nil)) (.node (some 37) (.node (some 383)
  (.node (some 505) .nil .nil) .nil) (.node (some 266) (.node (some 521) .nil .nil) .nil)))))))
  (.node (some 134) (.node (some 1) (.node (some 295) (.node (some 423) (.node (some 298) (.node
  (some 406) (.node (some 233) (.node (some 314) .nil .nil) (.node (some 569) .nil .nil)) (.node
  (some 431) (.node (some 36) .nil .nil) .nil)) (.node (some 506) (.node (some 300) (.node (some
  445) .nil .nil) .nil) (.node (some 538) (.node (some 57) .nil .nil) .nil))) (.node (some 110)
  (.node (some 250) (.node (some 489) (.node (some 166) .nil .nil) .nil) (.node (some 283)
  (.node (some 29) .nil .nil) .nil)) (.node (some 381) (.node (some 0) (.node (some 297) .nil
  .nil) .nil) (.node (some 455) (.node (some 313) .nil .nil) .nil)))) (.node (some 111) (.node
  (some 426) (.node (some 533) (.node (some 361) (.node (some 442) .nil .nil) (.node (some 697)
  .nil .nil)) (.node (some 697) (.node (some 0) .nil .nil) .nil)) (.node (some 253) (.node (some
  428) (.node (some 164) .nil .nil) .nil) (.node (some 327) (.node (some 185) .nil .nil) .nil)))
  (.node (some 278) (.node (some 378) (.node (some 1) (.node (some 317) .nil .nil) .nil) (.node
  (some 411) (.node (some 653) .nil .nil) .nil)) (.node (some 509) (.node (some 303) (.node
  (some 425) .nil .nil) .nil) (.node (some 21) (.node (some 441) .nil .nil) .nil))))) (.node
  (some 359) (.node (some 487) (.node (some 362) (.node (some 470) (.node (some 297) (.node
  (some 378) .nil .nil) (.node (some 633) .nil .nil)) (.node (some 495) (.node (some 37) .nil
  .nil) .nil)) (.node (some 166) (.node (some 364) (.node (some 509) .nil .nil) .nil) (.node
  (some 263) (.node (some 121) .nil .nil) .nil))) (.node (some 142) (.node (some 314) (.node
  (some 37) (.node (some 253) .nil .nil) .nil) (.node (some 347) (.node (some 589) .nil .nil)
  .nil)) (.node (some 445) (.node (some 239) (.node (some 361) .nil .nil) .nil) (.node (some
  519) (.node (some 377) .nil .nil) .nil)))) (.node (some 234) (.node (some 490) (.node (some 0)
  (.node (some 425) (.node (some 506) .nil .nil) .nil) (.node (some 147) (.node (some 1) .nil
  .nil) .nil)) (.node (some 317) (.node (some 492) (.node (some 233) .nil .nil) .nil) (.node
  (some 391) (.node (some 249) .nil .nil) .nil))) (.node (some 343) (.node (some 442) (.node
  (some 236) (.node (some 381) .nil .nil) .nil) (.node (some 475) (.node (some 0) .nil .nil)
  .nil)) (.node (some 164) (.node (some 367) (.node (some 489) .nil .nil) .nil) (.node (some
  250) (.node (some 505) .nil .nil) .nil)))))) (.node (some 263) (.node (some 327) (.node (some
  455) (.node (some 330) (.node (some 438) (.node (some 265) (.node (some 346) .nil .nil) (.node
  (some 601) .nil .nil)) (.node (some 463) (.node (some 697) .nil .nil) .nil)) (.node (some 120)
  (.node (some 332) (.node (some 477) .nil .nil) .nil) (.node (some 1) (.node (some 90) .nil
  .nil) .nil))) (.node (some 34) (.node (some 282) (.node (some 521) (.node (some 151) .nil
  .nil) .nil) (.node (some 315) (.node (some 557) .nil .nil) .nil)) (.node (some 413) (.node
  (some 137) (.node (some 330) .nil .nil) .nil) (.node (some 487) (.node (some 345) .nil .nil)
  .nil)))) (.node (some 132) (.node (some 458) (.node (some 1) (.node (some 393) (.node (some
  474) .nil .nil) .nil) (.node (some 39) (.node (some 1) .nil .nil) .nil)) (.node (some 285)
  (.node (some 460) (.node (some 129) .nil .nil) .nil) (.node (some 359) (.node (some 217) .nil
  .nil) .nil))) (.node (some 310) (.node (some 410) (.node (some 139) (.node (some 349) .nil
  .nil) .nil) (.node (some 443) (.node (some 685) .nil .nil) .nil)) (.node (some 119) (.node
  (some 335) (.node (some 457) .nil .nil) .nil) (.node (some 1) (.node (some 473) .nil .nil)
  .nil))))) (.node (some 391) (.node (some 519) (.node (some 394) (.node (some 503) (.node (some
  330) (.node (some 410) .nil .nil) (.node (some 665) .nil .nil)) (.node (some 538) (.node (some
  64) .nil .nil) .nil)) (.node (some 151) (.node (some 396) (.node (some 119) .nil .nil) .nil)
  (.node (some 295) (.node (some 153) .nil .nil) .nil))) (.node (some 246) (.node (some 346)
  (.node (some 127) (.node (some 285) .nil .nil) .nil) (.node (some 379) (.node (some 621) .nil
  .nil) .nil)) (.node (some 477) (.node (some 271) (.node (some 393) .nil .nil) .nil) (.node
  (some 697) (.node (some 409) .nil .nil) .nil)))) (.node (some 266) (.node (some 522) (.node
  (some 153) (.node (some 457) (.node (some 120) .nil .nil) .nil) (.node (some 251) (.node (some
  0) .nil .nil) .nil)) (.node (some 349) (.node (some 524) (.node (some 265) .nil .nil) .nil)
  (.node (some 423) (.node (some 281) .nil .nil) .nil))) (.node (some 374) (.node (some 474)
  (.node (some 268) (.node (some 413) .nil .nil) .nil) (.node (some 507) (.node (some 25) .nil
  .nil) .nil)) (.node (some 129) (.node (some 399) (.node (some 521) .nil .nil) .nil) (.node
  (some 282) (.node (some 537) .nil .nil) .nil)))))))) (.node (some 127) (.node (some 1) (.node
  (some 0) (.node (some 287) (.node (some 415) (.node (some 290) (.node (some 398) (.node (some
  153) (.node (some 316) .nil .nil) (.node (some 561) .nil .nil)) (.node (some 423) (.node (some
  1) .nil .nil) .nil)) (.node (some 498) (.node (some 292) (.node (some 438) .nil .nil) .nil)
  (.node (some 530) (.node (some 49) .nil .nil) .nil))) (.node (some 124) (.node (some 242)
  (.node (some 481) (.node (some 158) .nil .nil) .nil) (.node (some 275) (.node (some 21) .nil
  .nil) .nil)) (.node (some 373) (.node (some 1) (.node (some 289) .nil .nil) .nil) (.node (some
  447) (.node (some 305) .nil .nil) .nil)))) (.node (some 125) (.node (some 418) (.node (some
  525) (.node (some 353) (.node (some 434) .nil .nil) (.node (some 689) .nil .nil)) (.node (some
  0) (.node (some 88) .nil .nil) .nil)) (.node (some 245) (.node (some 420) (.node (some 1) .nil
  .nil) .nil) (.node (some 319) (.node (some 177) .nil .nil) .nil))) (.node (some 270) (.node
  (some 370) (.node (some 165) (.node (some 309) .nil .nil) .nil) (.node (some 403) (.node (some
  645) .nil .nil) .nil)) (.node (some 501) (.node (some 295) (.node (some 417) .nil .nil) .nil)
  (.node (some 43) (.node (some 433) .nil .nil) .nil))))) (.node (some 351) (.node (some 479)
  (.node (some 354) (.node (some 463) (.node (some 289) (.node (some 370) .nil .nil) (.node
  (some 625) .nil .nil)) (.node (some 487) (.node (some 1) .nil .nil) .nil)) (.node (some 158)
  (.node (some 356) (.node (some 501) .nil .nil) .nil) (.node (some 255) (.node (some 113) .nil
  .nil) .nil))) (.node (some 134) (.node (some 316) (.node (some 1) (.node (some 245) .nil .nil)
  .nil) (.node (some 339) (.node (some 581) .nil .nil) .nil)) (.node (some 438) (.node (some 1)
  (.node (some 353) .nil .nil) .nil) (.node (some 511) (.node (some 369) .nil .nil) .nil))))
  (.node (some 156) (.node (some 482) (.node (some 1) (.node (some 417) (.node (some 498) .nil
  .nil) .nil) (.node (some 139) (.node (some 152) .nil .nil) .nil)) (.node (some 309) (.node
  (some 484) (.node (some 153) .nil .nil) .nil) (.node (some 383) (.node (some 241) .nil .nil)
  .nil))) (.node (some 334) (.node (some 434) (.node (some 1) (.node (some 373) .nil .nil) .nil)
  (.node (some 467) (.node (some 40) .nil .nil) .nil)) (.node (some 1) (.node (some 359) (.node
  (some 481) .nil .nil) .nil) (.node (some 242) (.node (some 497) .nil .nil) .nil)))))) (.node
  (some 255) (.node (some 319) (.node (some 447) (.node (some 322) (.node (some 430) (.node
  (some 257) (.node (some 338) .nil .nil) (.node (some 593) .nil .nil)) (.node (some 455) (.node
  (some 39) .nil .nil) .nil)) (.node (some 697) (.node (some 324) (.node (some 469) .nil .nil)
  .nil) (.node (some 697) (.node (some 81) .nil .nil) .nil))) (.node (some 1) (.node (some 274)
  (.node (some 513) (.node (some 143) .nil .nil) .nil) (.node (some 307) (.node (some 549) .nil
  .nil) .nil)) (.node (some 406) (.node (some 129) (.node (some 321) .nil .nil) .nil) (.node
  (some 479) (.node (some 337) .nil .nil) .nil)))) (.node (some 1) (.node (some 450) (.node
  (some 42) (.node (some 385) (.node (some 466) .nil .nil) .nil) (.node (some 1) (.node (some
  109) .nil .nil) .nil)) (.node (some 277) (.node (some 452) (.node (some 45) .nil .nil) .nil)
  (.node (some 351) (.node (some 209) .nil .nil) .nil))) (.node (some 316) (.node (some 402)
  (.node (some 131) (.node (some 341) .nil .nil) .nil) (.node (some 435) (.node (some 677) .nil
  .nil) .nil)) (.node (some 1) (.node (some 327) (.node (some 449) .nil .nil) .nil) (.node (some
  43) (.node (some 465) .nil .nil) .nil))))) (.node (some 383) (.node (some 511) (.node (some
  386) (.node (some 494) (.node (some 321) (.node (some 402) .nil .nil) (.node (some 657) .nil
  .nil)) (.node (some 519) (.node (some 56) .nil .nil) .nil)) (.node (some 143) (.node (some
  388) (.node (some 1) .nil .nil) .nil) (.node (some 287) (.node (some 145) .nil .nil) .nil)))
  (.node (some 238) (.node (some 338) (.node (some 119) (.node (some 277) .nil .nil) .nil)
  (.node (some 371) (.node (some 613) .nil .nil) .nil)) (.node (some 469) (.node (some 263)
  (.node (some 385) .nil .nil) .nil) (.node (some 39) (.node (some 401) .nil .nil) .nil))))
  (.node (some 258) (.node (some 514) (.node (some 145) (.node (some 449) (.node (some 697) .nil
  .nil) .nil) (.node (some 243) (.node (some 150) .nil .nil) .nil)) (.node (some 341) (.node
  (some 516) (.node (some 257) .nil .nil) .nil) (.node (some 415) (.node (some 273) .nil .nil)
  .nil))) (.node (some 366) (.node (some 466) (.node (some 260) (.node (some 406) .nil .nil)
  .nil) (.node (some 499) (.node (some 17) .nil .nil) .nil)) (.node (some 45) (.node (some 391)
  (.node (some 513) .nil .nil) .nil) (.node (some 274) (.node (some 529) .nil .nil) .nil)))))))
  (.node (some 142) (.node (some 239) (.node (some 303) (.node (some 431) (.node (some 316)
  (.node (some 414) (.node (some 241) (.node (some 322) .nil .nil) (.node (some 577) .nil .nil))
  (.node (some 439) (.node (some 44) .nil .nil) .nil)) (.node (some 514) (.node (some 308)
  (.node (some 453) .nil .nil) .nil) (.node (some 1) (.node (some 65) .nil .nil) .nil))) (.node
  (some 1) (.node (some 258) (.node (some 497) (.node (some 1) .nil .nil) .nil) (.node (some
  291) (.node (some 15) .nil .nil) .nil)) (.node (some 389) (.node (some 160) (.node (some 305)
  .nil .nil) .nil) (.node (some 463) (.node (some 321) .nil .nil) .nil)))) (.node (some 1)
  (.node (some 434) (.node (some 697) (.node (some 369) (.node (some 450) .nil .nil) .nil)
  (.node (some 158) (.node (some 37) .nil .nil) .nil)) (.node (some 261) (.node (some 436)
  (.node (some 1) .nil .nil) .nil) (.node (some 335) (.node (some 193) .nil .nil) .nil))) (.node
  (some 286) (.node (some 386) (.node (some 36) (.node (some 325) .nil .nil) .nil) (.node (some
  419) (.node (some 661) .nil .nil) .nil)) (.node (some 517) (.node (some 311) (.node (some 433)
  .nil .nil) .nil) (.node (some 29) (.node (some 449) .nil .nil) .nil))))) (.node (some 367)
  (.node (some 495) (.node (some 370) (.node (some 478) (.node (some 305) (.node (some 386) .nil
  .nil) (.node (some 641) .nil .nil)) (.node (some 503) (.node (some 45) .nil .nil) .nil))
  (.node (some 1) (.node (some 372) (.node (some 517) .nil .nil) .nil) (.node (some 271) (.node
  (some 129) .nil .nil) .nil))) (.node (some 150) (.node (some 322) (.node (some 45) (.node
  (some 261) .nil .nil) .nil) (.node (some 355) (.node (some 597) .nil .nil) .nil)) (.node (some
  453) (.node (some 247) (.node (some 369) .nil .nil) .nil) (.node (some 538) (.node (some 385)
  .nil .nil) .nil)))) (.node (some 242) (.node (some 498) (.node (some 129) (.node (some 433)
  (.node (some 514) .nil .nil) .nil) (.node (some 155) (.node (some 134) .nil .nil) .nil))
  (.node (some 325) (.node (some 500) (.node (some 241) .nil .nil) .nil) (.node (some 399)
  (.node (some 257) .nil .nil) .nil))) (.node (some 350) (.node (some 450) (.node (some 244)
  (.node (some 389) .nil .nil) .nil) (.node (some 483) (.node (some 1) .nil .nil) .nil)) (.node
  (some 1) (.node (some 375) (.node (some 497) .nil .nil) .nil) (.node (some 258) (.node (some
  513) .nil .nil) .nil)))))) (.node (some 271) (.node (some 335) (.node (some 463) (.node (some
  338) (.node (some 446) (.node (some 273) (.node (some 354) .nil .nil) (.node (some 609) .nil
  .nil)) (.node (some 471) (.node (some 34) .nil .nil) .nil)) (.node (some 697) (.node (some
  340) (.node (some 485) .nil .nil) .nil) (.node (some 239) (.node (some 97) .nil .nil) .nil)))
  (.node (some 42) (.node (some 290) (.node (some 528) (.node (some 1) .nil .nil) .nil) (.node
  (some 323) (.node (some 565) .nil .nil) .nil)) (.node (some 421) (.node (some 145) (.node
  (some 337) .nil .nil) .nil) (.node (some 495) (.node (some 353) .nil .nil) .nil)))) (.node
  (some 141) (.node (some 466) (.node (some 1) (.node (some 401) (.node (some 482) .nil .nil)
  .nil) (.node (some 697) (.node (some 136) .nil .nil) .nil)) (.node (some 293) (.node (some
  468) (.node (some 137) .nil .nil) .nil) (.node (some 367) (.node (some 225) .nil .nil) .nil)))
  (.node (some 318) (.node (some 418) (.node (some 147) (.node (some 357) .nil .nil) .nil)
  (.node (some 451) (.node (some 693) .nil .nil) .nil)) (.node (some 127) (.node (some 343)
  (.node (some 465) .nil .nil) .nil) (.node (some 1) (.node (some 481) .nil .nil) .nil)))))
  (.node (some 399) (.node (some 538) (.node (some 402) (.node (some 510) (.node (some 337)
  (.node (some 418) .nil .nil) (.node (some 673) .nil .nil)) (.node (some 1) (.node (some 72)
  .nil .nil) .nil)) (.node (some 1) (.node (some 404) (.node (some 127) .nil .nil) .nil) (.node
  (some 303) (.node (some 161) .nil .nil) .nil))) (.node (some 254) (.node (some 354) (.node
  (some 113) (.node (some 293) .nil .nil) .nil) (.node (some 387) (.node (some 629) .nil .nil)
  .nil)) (.node (some 485) (.node (some 279) (.node (some 401) .nil .nil) .nil) (.node (some 16)
  (.node (some 417) .nil .nil) .nil)))) (.node (some 274) (.node (some 697) (.node (some 1)
  (.node (some 465) (.node (some 697) .nil .nil) .nil) (.node (some 259) (.node (some 1) .nil
  .nil) .nil)) (.node (some 357) (.node (some 1) (.node (some 273) .nil .nil) .nil) (.node (some
  431) (.node (some 289) .nil .nil) .nil))) (.node (some 382) (.node (some 482) (.node (some
  276) (.node (some 421) .nil .nil) .nil) (.node (some 515) (.node (some 33) .nil .nil) .nil))
  (.node (some 137) (.node (some 407) (.node (some 528) .nil .nil) .nil) (.node (some 290)
  (.node (some 545) .nil .nil) .nil))))))))))))
-- END trie

set_option maxRecDepth 100000 in
theorem phiTr_ok : phiTr.holds 0 phiT = true := by decide +kernel

theorem phiT_length : phiT.length = progN := by decide +kernel

/-- `m` with its pc map read from the trie: the same map. -/
def mF : RMap := { keepW := keptW, keepL := keptL, φ := fun p => (phiTr.idx progN p).getD 698 }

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
def goPc : List Nat := [3, 13, 20, 33, 48, 96, 109, 116, 129, 158, 168, 213, 223, 233, 541]

/-- A named place, by its text and the map. -/
def namedOK (mm : RMap) (p : Nat) (ins : Instr) : Bool :=
  match ins with
  | .assign x (.lit j) =>
      (x == "op" && mm.φ p == 1 && decide (j < 15) && mm.φ (p + 1) == goPc.getD j 0) ||
      (x == "lk" && j == 0 && mm.φ p == 234 && mm.φ (p + 1) == 235) ||
      (x == "t_" && j == 0 && mm.φ p == 524 && mm.φ (p + 1) == 537)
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
theorem cls_chunk47 : (List.range' 4700 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk48 : (List.range' 4800 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk49 : (List.range' 4900 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk50 : (List.range' 5000 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk51 : (List.range' 5100 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk52 : (List.range' 5200 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk53 : (List.range' 5300 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk54 : (List.range' 5400 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk55 : (List.range' 5500 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk56 : (List.range' 5600 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk57 : (List.range' 5700 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk58 : (List.range' 5800 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk59 : (List.range' 5900 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk60 : (List.range' 6000 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk61 : (List.range' 6100 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk62 : (List.range' 6200 95).all cls = true := by cls_chunk

theorem cls_chunk_all (p : Nat) (hp : p < 6295) : cls p = true := by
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
  by_cases h47 : p < 4800
  · exact List.all_eq_true.1 cls_chunk47 p (hmem 4700 100 (by omega) (by omega))
  by_cases h48 : p < 4900
  · exact List.all_eq_true.1 cls_chunk48 p (hmem 4800 100 (by omega) (by omega))
  by_cases h49 : p < 5000
  · exact List.all_eq_true.1 cls_chunk49 p (hmem 4900 100 (by omega) (by omega))
  by_cases h50 : p < 5100
  · exact List.all_eq_true.1 cls_chunk50 p (hmem 5000 100 (by omega) (by omega))
  by_cases h51 : p < 5200
  · exact List.all_eq_true.1 cls_chunk51 p (hmem 5100 100 (by omega) (by omega))
  by_cases h52 : p < 5300
  · exact List.all_eq_true.1 cls_chunk52 p (hmem 5200 100 (by omega) (by omega))
  by_cases h53 : p < 5400
  · exact List.all_eq_true.1 cls_chunk53 p (hmem 5300 100 (by omega) (by omega))
  by_cases h54 : p < 5500
  · exact List.all_eq_true.1 cls_chunk54 p (hmem 5400 100 (by omega) (by omega))
  by_cases h55 : p < 5600
  · exact List.all_eq_true.1 cls_chunk55 p (hmem 5500 100 (by omega) (by omega))
  by_cases h56 : p < 5700
  · exact List.all_eq_true.1 cls_chunk56 p (hmem 5600 100 (by omega) (by omega))
  by_cases h57 : p < 5800
  · exact List.all_eq_true.1 cls_chunk57 p (hmem 5700 100 (by omega) (by omega))
  by_cases h58 : p < 5900
  · exact List.all_eq_true.1 cls_chunk58 p (hmem 5800 100 (by omega) (by omega))
  by_cases h59 : p < 6000
  · exact List.all_eq_true.1 cls_chunk59 p (hmem 5900 100 (by omega) (by omega))
  by_cases h60 : p < 6100
  · exact List.all_eq_true.1 cls_chunk60 p (hmem 6000 100 (by omega) (by omega))
  by_cases h61 : p < 6200
  · exact List.all_eq_true.1 cls_chunk61 p (hmem 6100 100 (by omega) (by omega))
  exact List.all_eq_true.1 cls_chunk62 p (hmem 6200 95 (by omega) (by omega))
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
  [(4, 382), (388, 423), (446, 446), (466, 763), (769, 809), (852, 852), (942, 942), (946, 946),
   (969, 969), (982, 982), (998, 998), (1003, 1003), (1045, 1045), (1077, 1077), (1102, 1102),
   (1142, 1142), (1207, 1579), (1585, 1620), (1643, 1643), (1663, 1960), (1966, 2006), (2049,
   2049), (2139, 2139), (2143, 2143), (2166, 2166), (2179, 2179), (2195, 2195), (2200, 2200),
   (2242, 2242), (2274, 2274), (2299, 2299), (2339, 2339), (2404, 2445), (2487, 2487), (2507,
   2809), (2815, 2850), (2873, 2873), (2893, 3190), (3196, 3236), (3279, 3279), (3369, 3369),
   (3373, 3373), (3396, 3396), (3409, 3409), (3425, 3425), (3430, 3430), (3472, 3472), (3504,
   3504), (3529, 3529), (3569, 3569), (3634, 3934), (4023, 4331), (4337, 4372), (4395, 4395),
   (4415, 4712), (4718, 4758), (4801, 4801), (4891, 4891), (4895, 4895), (4918, 4918), (4931,
   4931), (4947, 4947), (4952, 4952), (4994, 4994), (5026, 5026), (5051, 5051), (5091, 5091),
   (5234, 5234), (5247, 5247), (5263, 5263), (5314, 5314), (5348, 5348), (5377, 5396), (5440,
   5440), (5445, 5445), (5487, 5487), (5510, 5510), (5523, 5523), (5537, 5537), (5657, 5657),
   (5670, 5670), (5686, 5686), (5737, 5737), (5775, 5775), (5805, 5805), (5899, 5899), (5903,
   5903), (5926, 5926), (5939, 5939), (5955, 5955), (5960, 5960), (6002, 6002), (6034, 6034),
   (6059, 6059), (6099, 6099), (6164, 6164), (6169, 6169), (6211, 6211), (6234, 6234), (6247,
   6247), (6261, 6261)]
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
theorem hand_chunk47 : (List.range' 4700 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk48 : (List.range' 4800 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk49 : (List.range' 4900 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk50 : (List.range' 5000 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk51 : (List.range' 5100 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk52 : (List.range' 5200 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk53 : (List.range' 5300 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk54 : (List.range' 5400 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk55 : (List.range' 5500 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk56 : (List.range' 5600 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk57 : (List.range' 5700 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk58 : (List.range' 5800 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk59 : (List.range' 5900 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk60 : (List.range' 6000 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk61 : (List.range' 6100 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk62 : (List.range' 6200 95).all handAt = true := by hand_chunk

theorem hand_chunk_all (p : Nat) (hp : p < 6295) : handAt p = true := by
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
  by_cases h47 : p < 4800
  · exact List.all_eq_true.1 hand_chunk47 p (hmem 4700 100 (by omega) (by omega))
  by_cases h48 : p < 4900
  · exact List.all_eq_true.1 hand_chunk48 p (hmem 4800 100 (by omega) (by omega))
  by_cases h49 : p < 5000
  · exact List.all_eq_true.1 hand_chunk49 p (hmem 4900 100 (by omega) (by omega))
  by_cases h50 : p < 5100
  · exact List.all_eq_true.1 hand_chunk50 p (hmem 5000 100 (by omega) (by omega))
  by_cases h51 : p < 5200
  · exact List.all_eq_true.1 hand_chunk51 p (hmem 5100 100 (by omega) (by omega))
  by_cases h52 : p < 5300
  · exact List.all_eq_true.1 hand_chunk52 p (hmem 5200 100 (by omega) (by omega))
  by_cases h53 : p < 5400
  · exact List.all_eq_true.1 hand_chunk53 p (hmem 5300 100 (by omega) (by omega))
  by_cases h54 : p < 5500
  · exact List.all_eq_true.1 hand_chunk54 p (hmem 5400 100 (by omega) (by omega))
  by_cases h55 : p < 5600
  · exact List.all_eq_true.1 hand_chunk55 p (hmem 5500 100 (by omega) (by omega))
  by_cases h56 : p < 5700
  · exact List.all_eq_true.1 hand_chunk56 p (hmem 5600 100 (by omega) (by omega))
  by_cases h57 : p < 5800
  · exact List.all_eq_true.1 hand_chunk57 p (hmem 5700 100 (by omega) (by omega))
  by_cases h58 : p < 5900
  · exact List.all_eq_true.1 hand_chunk58 p (hmem 5800 100 (by omega) (by omega))
  by_cases h59 : p < 6000
  · exact List.all_eq_true.1 hand_chunk59 p (hmem 5900 100 (by omega) (by omega))
  by_cases h60 : p < 6100
  · exact List.all_eq_true.1 hand_chunk60 p (hmem 6000 100 (by omega) (by omega))
  by_cases h61 : p < 6200
  · exact List.all_eq_true.1 hand_chunk61 p (hmem 6100 100 (by omega) (by omega))
  exact List.all_eq_true.1 hand_chunk62 p (hmem 6200 95 (by omega) (by omega))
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
  [(60, 60), (157, 157), (161, 161), (184, 184), (197, 197), (213, 213), (218, 218), (260, 260),
   (292, 292), (317, 317), (357, 357), (429, 464), (538, 538), (542, 542), (565, 565), (578,
   578), (594, 594), (599, 599), (641, 641), (673, 673), (698, 698), (738, 738), (815, 823),
   (839, 839), (852, 852), (942, 942), (946, 946), (969, 969), (982, 982), (998, 998), (1003,
   1003), (1045, 1045), (1077, 1077), (1102, 1102), (1142, 1142), (1186, 1191), (1257, 1257),
   (1354, 1354), (1358, 1358), (1381, 1381), (1394, 1394), (1410, 1410), (1415, 1415), (1457,
   1457), (1489, 1489), (1514, 1514), (1554, 1554), (1626, 1661), (1735, 1735), (1739, 1739),
   (1762, 1762), (1775, 1775), (1791, 1791), (1796, 1796), (1838, 1838), (1870, 1870), (1895,
   1895), (1935, 1935), (2012, 2020), (2036, 2036), (2049, 2049), (2139, 2139), (2143, 2143),
   (2166, 2166), (2179, 2179), (2195, 2195), (2200, 2200), (2242, 2242), (2274, 2274), (2299,
   2299), (2339, 2339), (2383, 2388), (2451, 2461), (2487, 2487), (2584, 2584), (2588, 2588),
   (2611, 2611), (2624, 2624), (2640, 2640), (2645, 2645), (2687, 2687), (2719, 2719), (2744,
   2744), (2784, 2784), (2856, 2891), (2965, 2965), (2969, 2969), (2992, 2992), (3005, 3005),
   (3021, 3021), (3026, 3026), (3068, 3068), (3100, 3100), (3125, 3125), (3165, 3165), (3242,
   3250), (3266, 3266), (3279, 3279), (3369, 3369), (3373, 3373), (3396, 3396), (3409, 3409),
   (3425, 3425), (3430, 3430), (3472, 3472), (3504, 3504), (3529, 3529), (3569, 3569), (3613,
   3618), (3709, 3709), (3713, 3713), (3736, 3736), (3749, 3749), (3765, 3765), (3770, 3770),
   (3812, 3812), (3844, 3844), (3869, 3869), (3909, 3909), (3940, 3946), (3962, 3974), (4106,
   4106), (4110, 4110), (4133, 4133), (4146, 4146), (4162, 4162), (4167, 4167), (4209, 4209),
   (4241, 4241), (4266, 4266), (4306, 4306), (4378, 4413), (4487, 4487), (4491, 4491), (4514,
   4514), (4527, 4527), (4543, 4543), (4548, 4548), (4590, 4590), (4622, 4622), (4647, 4647),
   (4687, 4687), (4764, 4772), (4788, 4788), (4801, 4801), (4891, 4891), (4895, 4895), (4918,
   4918), (4931, 4931), (4947, 4947), (4952, 4952), (4994, 4994), (5026, 5026), (5051, 5051),
   (5091, 5091), (5135, 5141), (5157, 5162), (5178, 5183), (5199, 5204), (5220, 5276), (5314,
   5314), (5348, 5348), (5370, 5375), (5440, 5440), (5445, 5445), (5487, 5487), (5510, 5510),
   (5523, 5523), (5537, 5537), (5657, 5657), (5670, 5670), (5686, 5686), (5737, 5737), (5775,
   5775), (5805, 5805), (5899, 5899), (5903, 5903), (5926, 5926), (5939, 5939), (5955, 5955),
   (5960, 5960), (6002, 6002), (6034, 6034), (6059, 6059), (6099, 6099), (6164, 6164), (6169,
   6169), (6211, 6211), (6234, 6234), (6247, 6247), (6261, 6261)]
def useR : List (Nat × Nat) :=
  [(60, 60), (157, 157), (161, 161), (184, 184), (197, 197), (213, 213), (218, 218), (260, 260),
   (292, 292), (317, 317), (357, 357), (432, 433), (446, 446), (538, 538), (542, 542), (565,
   565), (578, 578), (594, 594), (599, 599), (641, 641), (673, 673), (698, 698), (738, 738),
   (818, 823), (839, 839), (852, 852), (942, 942), (946, 946), (969, 969), (982, 982), (998,
   998), (1003, 1003), (1045, 1045), (1077, 1077), (1102, 1102), (1142, 1142), (1187, 1191),
   (1257, 1257), (1354, 1354), (1358, 1358), (1381, 1381), (1394, 1394), (1410, 1410), (1415,
   1415), (1457, 1457), (1489, 1489), (1514, 1514), (1554, 1554), (1629, 1630), (1643, 1643),
   (1735, 1735), (1739, 1739), (1762, 1762), (1775, 1775), (1791, 1791), (1796, 1796), (1838,
   1838), (1870, 1870), (1895, 1895), (1935, 1935), (2015, 2020), (2036, 2036), (2049, 2049),
   (2139, 2139), (2143, 2143), (2166, 2166), (2179, 2179), (2195, 2195), (2200, 2200), (2242,
   2242), (2274, 2274), (2299, 2299), (2339, 2339), (2384, 2388), (2454, 2461), (2487, 2487),
   (2584, 2584), (2588, 2588), (2611, 2611), (2624, 2624), (2640, 2640), (2645, 2645), (2687,
   2687), (2719, 2719), (2744, 2744), (2784, 2784), (2859, 2860), (2873, 2873), (2965, 2965),
   (2969, 2969), (2992, 2992), (3005, 3005), (3021, 3021), (3026, 3026), (3068, 3068), (3100,
   3100), (3125, 3125), (3165, 3165), (3245, 3250), (3266, 3266), (3279, 3279), (3369, 3369),
   (3373, 3373), (3396, 3396), (3409, 3409), (3425, 3425), (3430, 3430), (3472, 3472), (3504,
   3504), (3529, 3529), (3569, 3569), (3614, 3618), (3709, 3709), (3713, 3713), (3736, 3736),
   (3749, 3749), (3765, 3765), (3770, 3770), (3812, 3812), (3844, 3844), (3869, 3869), (3909,
   3909), (4106, 4106), (4110, 4110), (4133, 4133), (4146, 4146), (4162, 4162), (4167, 4167),
   (4209, 4209), (4241, 4241), (4266, 4266), (4306, 4306), (4381, 4382), (4395, 4395), (4487,
   4487), (4491, 4491), (4514, 4514), (4527, 4527), (4543, 4543), (4548, 4548), (4590, 4590),
   (4622, 4622), (4647, 4647), (4687, 4687), (4767, 4772), (4788, 4788), (4801, 4801), (4891,
   4891), (4895, 4895), (4918, 4918), (4931, 4931), (4947, 4947), (4952, 4952), (4994, 4994),
   (5026, 5026), (5051, 5051), (5091, 5091), (5136, 5141), (5157, 5162), (5178, 5183), (5199,
   5204), (5220, 5276), (5314, 5314), (5348, 5348), (5440, 5440), (5445, 5445), (5487, 5487),
   (5510, 5510), (5523, 5523), (5537, 5537), (5657, 5657), (5670, 5670), (5686, 5686), (5737,
   5737), (5775, 5775), (5805, 5805), (5899, 5899), (5903, 5903), (5926, 5926), (5939, 5939),
   (5955, 5955), (5960, 5960), (6002, 6002), (6034, 6034), (6059, 6059), (6099, 6099), (6164,
   6164), (6169, 6169), (6211, 6211), (6234, 6234), (6247, 6247), (6261, 6261)]
-- END use

def inR (R : List (Nat × Nat)) (p : Nat) : Bool := R.any fun r => decide (r.1 ≤ p) && decide (p ≤ r.2)

/-- The places `R` are entered only by an edge `E` admits, or from
inside by an instruction that assigns none of `xs`
(files/calls_fdg_tab.lean's `regOK`). -/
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
theorem cv_chunk47 : (List.range' 4700 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk48 : (List.range' 4800 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk49 : (List.range' 4900 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk50 : (List.range' 5000 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk51 : (List.range' 5100 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk52 : (List.range' 5200 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk53 : (List.range' 5300 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk54 : (List.range' 5400 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk55 : (List.range' 5500 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk56 : (List.range' 5600 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk57 : (List.range' 5700 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk58 : (List.range' 5800 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk59 : (List.range' 5900 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk60 : (List.range' 6000 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk61 : (List.range' 6100 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk62 : (List.range' 6200 95).all cvAt = true := by cv_chunk

theorem cv_chunk_all (p : Nat) (hp : p < 6295) : cvAt p = true := by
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
  by_cases h47 : p < 4800
  · exact List.all_eq_true.1 cv_chunk47 p (hmem 4700 100 (by omega) (by omega))
  by_cases h48 : p < 4900
  · exact List.all_eq_true.1 cv_chunk48 p (hmem 4800 100 (by omega) (by omega))
  by_cases h49 : p < 5000
  · exact List.all_eq_true.1 cv_chunk49 p (hmem 4900 100 (by omega) (by omega))
  by_cases h50 : p < 5100
  · exact List.all_eq_true.1 cv_chunk50 p (hmem 5000 100 (by omega) (by omega))
  by_cases h51 : p < 5200
  · exact List.all_eq_true.1 cv_chunk51 p (hmem 5100 100 (by omega) (by omega))
  by_cases h52 : p < 5300
  · exact List.all_eq_true.1 cv_chunk52 p (hmem 5200 100 (by omega) (by omega))
  by_cases h53 : p < 5400
  · exact List.all_eq_true.1 cv_chunk53 p (hmem 5300 100 (by omega) (by omega))
  by_cases h54 : p < 5500
  · exact List.all_eq_true.1 cv_chunk54 p (hmem 5400 100 (by omega) (by omega))
  by_cases h55 : p < 5600
  · exact List.all_eq_true.1 cv_chunk55 p (hmem 5500 100 (by omega) (by omega))
  by_cases h56 : p < 5700
  · exact List.all_eq_true.1 cv_chunk56 p (hmem 5600 100 (by omega) (by omega))
  by_cases h57 : p < 5800
  · exact List.all_eq_true.1 cv_chunk57 p (hmem 5700 100 (by omega) (by omega))
  by_cases h58 : p < 5900
  · exact List.all_eq_true.1 cv_chunk58 p (hmem 5800 100 (by omega) (by omega))
  by_cases h59 : p < 6000
  · exact List.all_eq_true.1 cv_chunk59 p (hmem 5900 100 (by omega) (by omega))
  by_cases h60 : p < 6100
  · exact List.all_eq_true.1 cv_chunk60 p (hmem 6000 100 (by omega) (by omega))
  by_cases h61 : p < 6200
  · exact List.all_eq_true.1 cv_chunk61 p (hmem 6100 100 (by omega) (by omega))
  exact List.all_eq_true.1 cv_chunk62 p (hmem 6200 95 (by omega) (by omega))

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
theorem use_chunk47 : (List.range' 4700 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk48 : (List.range' 4800 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk49 : (List.range' 4900 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk50 : (List.range' 5000 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk51 : (List.range' 5100 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk52 : (List.range' 5200 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk53 : (List.range' 5300 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk54 : (List.range' 5400 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk55 : (List.range' 5500 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk56 : (List.range' 5600 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk57 : (List.range' 5700 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk58 : (List.range' 5800 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk59 : (List.range' 5900 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk60 : (List.range' 6000 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk61 : (List.range' 6100 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk62 : (List.range' 6200 95).all useAt = true := by use_chunk

theorem use_chunk_all (p : Nat) (hp : p < 6295) : useAt p = true := by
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
  by_cases h47 : p < 4800
  · exact List.all_eq_true.1 use_chunk47 p (hmem 4700 100 (by omega) (by omega))
  by_cases h48 : p < 4900
  · exact List.all_eq_true.1 use_chunk48 p (hmem 4800 100 (by omega) (by omega))
  by_cases h49 : p < 5000
  · exact List.all_eq_true.1 use_chunk49 p (hmem 4900 100 (by omega) (by omega))
  by_cases h50 : p < 5100
  · exact List.all_eq_true.1 use_chunk50 p (hmem 5000 100 (by omega) (by omega))
  by_cases h51 : p < 5200
  · exact List.all_eq_true.1 use_chunk51 p (hmem 5100 100 (by omega) (by omega))
  by_cases h52 : p < 5300
  · exact List.all_eq_true.1 use_chunk52 p (hmem 5200 100 (by omega) (by omega))
  by_cases h53 : p < 5400
  · exact List.all_eq_true.1 use_chunk53 p (hmem 5300 100 (by omega) (by omega))
  by_cases h54 : p < 5500
  · exact List.all_eq_true.1 use_chunk54 p (hmem 5400 100 (by omega) (by omega))
  by_cases h55 : p < 5600
  · exact List.all_eq_true.1 use_chunk55 p (hmem 5500 100 (by omega) (by omega))
  by_cases h56 : p < 5700
  · exact List.all_eq_true.1 use_chunk56 p (hmem 5600 100 (by omega) (by omega))
  by_cases h57 : p < 5800
  · exact List.all_eq_true.1 use_chunk57 p (hmem 5700 100 (by omega) (by omega))
  by_cases h58 : p < 5900
  · exact List.all_eq_true.1 use_chunk58 p (hmem 5800 100 (by omega) (by omega))
  by_cases h59 : p < 6000
  · exact List.all_eq_true.1 use_chunk59 p (hmem 5900 100 (by omega) (by omega))
  by_cases h60 : p < 6100
  · exact List.all_eq_true.1 use_chunk60 p (hmem 6000 100 (by omega) (by omega))
  by_cases h61 : p < 6200
  · exact List.all_eq_true.1 use_chunk61 p (hmem 6100 100 (by omega) (by omega))
  exact List.all_eq_true.1 use_chunk62 p (hmem 6200 95 (by omega) (by omega))
-- END usechunks

/-! ## sys_getcwd's use

`cwdR`: the places entered only by the assignment `cwd = hv`
(`fscontext_cwd`'s answer is the hand's vnode), or from one another
by an instruction that assigns neither. The use (`vfs_path_of`: the
`choose` of its result) is one of them and stands where vnode.lean's
program is at its loop's top (`paths_ok`). -/

-- BEGIN cwd
def cwdR : List (Nat × Nat) :=
  [(60, 60), (157, 157), (161, 161), (184, 184), (197, 197), (213, 213), (218, 218), (260, 260),
   (292, 292), (317, 317), (357, 357), (446, 446), (538, 538), (542, 542), (565, 565), (578,
   578), (594, 594), (599, 599), (641, 641), (673, 673), (698, 698), (738, 738), (852, 852),
   (942, 942), (946, 946), (969, 969), (982, 982), (998, 998), (1003, 1003), (1045, 1045),
   (1077, 1077), (1102, 1102), (1142, 1142), (1257, 1257), (1354, 1354), (1358, 1358), (1381,
   1381), (1394, 1394), (1410, 1410), (1415, 1415), (1457, 1457), (1489, 1489), (1514, 1514),
   (1554, 1554), (1643, 1643), (1735, 1735), (1739, 1739), (1762, 1762), (1775, 1775), (1791,
   1791), (1796, 1796), (1838, 1838), (1870, 1870), (1895, 1895), (1935, 1935), (2049, 2049),
   (2139, 2139), (2143, 2143), (2166, 2166), (2179, 2179), (2195, 2195), (2200, 2200), (2242,
   2242), (2274, 2274), (2299, 2299), (2339, 2339), (2487, 2487), (2584, 2584), (2588, 2588),
   (2611, 2611), (2624, 2624), (2640, 2640), (2645, 2645), (2687, 2687), (2719, 2719), (2744,
   2744), (2784, 2784), (2873, 2873), (2965, 2965), (2969, 2969), (2992, 2992), (3005, 3005),
   (3021, 3021), (3026, 3026), (3068, 3068), (3100, 3100), (3125, 3125), (3165, 3165), (3279,
   3279), (3369, 3369), (3373, 3373), (3396, 3396), (3409, 3409), (3425, 3425), (3430, 3430),
   (3472, 3472), (3504, 3504), (3529, 3529), (3569, 3569), (3709, 3709), (3713, 3713), (3736,
   3736), (3749, 3749), (3765, 3765), (3770, 3770), (3812, 3812), (3844, 3844), (3869, 3869),
   (3909, 3909), (4106, 4106), (4110, 4110), (4133, 4133), (4146, 4146), (4162, 4162), (4167,
   4167), (4209, 4209), (4241, 4241), (4266, 4266), (4306, 4306), (4395, 4395), (4487, 4487),
   (4491, 4491), (4514, 4514), (4527, 4527), (4543, 4543), (4548, 4548), (4590, 4590), (4622,
   4622), (4647, 4647), (4687, 4687), (4801, 4801), (4891, 4891), (4895, 4895), (4918, 4918),
   (4931, 4931), (4947, 4947), (4952, 4952), (4994, 4994), (5026, 5026), (5051, 5051), (5091,
   5091), (5234, 5234), (5247, 5247), (5263, 5263), (5314, 5314), (5348, 5348), (5413, 5577),
   (5657, 5657), (5670, 5670), (5686, 5686), (5737, 5737), (5775, 5775), (5805, 5805), (5899,
   5899), (5903, 5903), (5926, 5926), (5939, 5939), (5955, 5955), (5960, 5960), (6002, 6002),
   (6034, 6034), (6059, 6059), (6099, 6099), (6164, 6164), (6169, 6169), (6211, 6211), (6234,
   6234), (6247, 6247), (6261, 6261)]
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
theorem cwd_chunk47 : (List.range' 4700 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk48 : (List.range' 4800 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk49 : (List.range' 4900 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk50 : (List.range' 5000 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk51 : (List.range' 5100 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk52 : (List.range' 5200 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk53 : (List.range' 5300 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk54 : (List.range' 5400 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk55 : (List.range' 5500 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk56 : (List.range' 5600 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk57 : (List.range' 5700 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk58 : (List.range' 5800 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk59 : (List.range' 5900 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk60 : (List.range' 6000 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk61 : (List.range' 6100 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk62 : (List.range' 6200 95).all cwdAt = true := by cwd_chunk

theorem cwd_chunk_all (p : Nat) (hp : p < 6295) : cwdAt p = true := by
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
  by_cases h47 : p < 4800
  · exact List.all_eq_true.1 cwd_chunk47 p (hmem 4700 100 (by omega) (by omega))
  by_cases h48 : p < 4900
  · exact List.all_eq_true.1 cwd_chunk48 p (hmem 4800 100 (by omega) (by omega))
  by_cases h49 : p < 5000
  · exact List.all_eq_true.1 cwd_chunk49 p (hmem 4900 100 (by omega) (by omega))
  by_cases h50 : p < 5100
  · exact List.all_eq_true.1 cwd_chunk50 p (hmem 5000 100 (by omega) (by omega))
  by_cases h51 : p < 5200
  · exact List.all_eq_true.1 cwd_chunk51 p (hmem 5100 100 (by omega) (by omega))
  by_cases h52 : p < 5300
  · exact List.all_eq_true.1 cwd_chunk52 p (hmem 5200 100 (by omega) (by omega))
  by_cases h53 : p < 5400
  · exact List.all_eq_true.1 cwd_chunk53 p (hmem 5300 100 (by omega) (by omega))
  by_cases h54 : p < 5500
  · exact List.all_eq_true.1 cwd_chunk54 p (hmem 5400 100 (by omega) (by omega))
  by_cases h55 : p < 5600
  · exact List.all_eq_true.1 cwd_chunk55 p (hmem 5500 100 (by omega) (by omega))
  by_cases h56 : p < 5700
  · exact List.all_eq_true.1 cwd_chunk56 p (hmem 5600 100 (by omega) (by omega))
  by_cases h57 : p < 5800
  · exact List.all_eq_true.1 cwd_chunk57 p (hmem 5700 100 (by omega) (by omega))
  by_cases h58 : p < 5900
  · exact List.all_eq_true.1 cwd_chunk58 p (hmem 5800 100 (by omega) (by omega))
  by_cases h59 : p < 6000
  · exact List.all_eq_true.1 cwd_chunk59 p (hmem 5900 100 (by omega) (by omega))
  by_cases h60 : p < 6100
  · exact List.all_eq_true.1 cwd_chunk60 p (hmem 6000 100 (by omega) (by omega))
  by_cases h61 : p < 6200
  · exact List.all_eq_true.1 cwd_chunk61 p (hmem 6100 100 (by omega) (by omega))
  exact List.all_eq_true.1 cwd_chunk62 p (hmem 6200 95 (by omega) (by omega))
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
