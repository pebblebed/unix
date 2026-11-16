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
  (524), next where that test goes with none (537).
-/

set_option warningAsError true

namespace Files.CallsVn
open Model

set_option maxRecDepth 100000 in
-- BEGIN prog
def progL : List Instr :=
    [
      .br .tt 6161,   -- 0
      .choose "again" (.lit 2),   -- 1
      .br (.ne (.var "again") (.lit 0)) 5464,   -- 2
      .br (.and (.eq (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 5462,   -- 3
      .choose "dirfd" (.lit 18446744073709551616),   -- 4
      .choose "atflags" (.lit 18446744073709551616),   -- 5
      .choose "mode" (.lit 18446744073709551616),   -- 6
      .choose "flags" (.lit 18446744073709551616),   -- 7
      .choose "n" (.lit 18446744073709551616),   -- 8
      .choose "kind" (.lit 6),   -- 9
      .br (.eq (.var "kind") (.lit 0)) 1138,   -- 10
      .choose "ce" (.lit 2),   -- 11
      .br (.ne (.var "ce") (.lit 0)) 397,   -- 12
      .choose "a" (.lit 2),   -- 13
      .br (.eq (.var "a") (.lit 0)) 17,   -- 14
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 15
      .jmp 396,   -- 16
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 319,   -- 17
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
      .br (.ne (.var "root") (.sym "NULL" 0)) 309,   -- 46
      .assign "stk" (.lit 0),   -- 47
      .assign "cur" (.var "start"),   -- 48
      .assign "nl" (.lit 0),   -- 49
      .choose "wk" (.lit 2),   -- 50
      .br (.ne (.var "wk") (.lit 0)) 64,   -- 51
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 52
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 53
      .br (.ne (.var "sn") (.var "ov")) 58,   -- 54
      .assign "ov" (.var "sn"),   -- 55
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 56
      .jmp 54,   -- 57
      .br (.eq (.var "ov") (.lit 1)) 61,   -- 58
      .prim "vnode_release(cur)",   -- 59
      .jmp 61,   -- 60
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 61
      .assign "cur" (.var "root"),   -- 62
      .jmp 64,   -- 63
      .br .tt 278,   -- 64
      .choose "wk" (.lit 5),   -- 65
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 103,   -- 66
      .choose "lnk" (.lit 4),   -- 67
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 68
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 73,   -- 69
      .choose "lnk" (.lit 4),   -- 70
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 71
      .jmp 69,   -- 72
      .assign "stk" (.var "sq"),   -- 73
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 93,   -- 74
      .choose "nd" (.lit 2),   -- 75
      .br (.ne (.var "nd") (.lit 0)) 89,   -- 76
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 77
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 78
      .br (.ne (.var "sn") (.var "ov")) 83,   -- 79
      .assign "ov" (.var "sn"),   -- 80
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 81
      .jmp 79,   -- 82
      .br (.eq (.var "ov") (.lit 1)) 86,   -- 83
      .prim "vnode_release(cur)",   -- 84
      .jmp 86,   -- 85
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 86
      .jmp 278,   -- 87
      .jmp 92,   -- 88
      .assign "w" (.var "cur"),   -- 89
      .assign "r" (.lit 0),   -- 90
      .jmp 278,   -- 91
      .jmp 102,   -- 92
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 93
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 94
      .br (.ne (.var "sn") (.var "ov")) 99,   -- 95
      .assign "ov" (.var "sn"),   -- 96
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 97
      .jmp 95,   -- 98
      .br (.eq (.var "ov") (.lit 1)) 102,   -- 99
      .prim "vnode_release(lnk)",   -- 100
      .jmp 102,   -- 101
      .jmp 277,   -- 102
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 116,   -- 103
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 104
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 105
      .br (.ne (.var "sn") (.var "ov")) 110,   -- 106
      .assign "ov" (.var "sn"),   -- 107
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 108
      .jmp 106,   -- 109
      .br (.eq (.var "ov") (.lit 1)) 113,   -- 110
      .prim "vnode_release(cur)",   -- 111
      .jmp 113,   -- 112
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 113
      .jmp 278,   -- 114
      .jmp 116,   -- 115
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 129,   -- 116
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 117
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 118
      .br (.ne (.var "sn") (.var "ov")) 123,   -- 119
      .assign "ov" (.var "sn"),   -- 120
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 121
      .jmp 119,   -- 122
      .br (.eq (.var "ov") (.lit 1)) 126,   -- 123
      .prim "vnode_release(cur)",   -- 124
      .jmp 126,   -- 125
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 126
      .jmp 278,   -- 127
      .jmp 129,   -- 128
      .assign "dir" (.var "cur"),   -- 129
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 130
      .choose "sk" (.lit 4),   -- 131
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 145,   -- 132
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 133
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 134
      .br (.ne (.var "sn") (.var "ov")) 139,   -- 135
      .assign "ov" (.var "sn"),   -- 136
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 137
      .jmp 135,   -- 138
      .br (.eq (.var "ov") (.lit 1)) 142,   -- 139
      .prim "vnode_release(dir)",   -- 140
      .jmp 142,   -- 141
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 142
      .jmp 212,   -- 143
      .jmp 145,   -- 144
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 150,   -- 145
      .assign "w" (.var "dir"),   -- 146
      .assign "r" (.lit 0),   -- 147
      .jmp 212,   -- 148
      .jmp 150,   -- 149
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 174,   -- 150
      .choose "m" (.lit 3),   -- 151
      .br (.ne (.var "m") (.sym "NULL" 0)) 173,   -- 152
      .load "x" (Ref.at "mcov" (.var "m")),   -- 153
      .br (.ne (.var "x") (.sym "NULL" 0)) 157,   -- 154
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 155
      .jmp 157,   -- 156
      .assign "c" (.var "x"),   -- 157
      .br (.ne (.var "c") (.sym "NULL" 0)) 171,   -- 158
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 159
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 160
      .br (.ne (.var "sn") (.var "ov")) 165,   -- 161
      .assign "ov" (.var "sn"),   -- 162
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 163
      .jmp 161,   -- 164
      .br (.eq (.var "ov") (.lit 1)) 168,   -- 165
      .prim "vnode_release(dir)",   -- 166
      .jmp 168,   -- 167
      .assign "dir" (.var "c"),   -- 168
      .choose "m" (.lit 3),   -- 169
      .jmp 172,   -- 170
      .assign "m" (.sym "NULL" 0),   -- 171
      .jmp 152,   -- 172
      .jmp 174,   -- 173
      .choose "w" (.lit 4),   -- 174
      .br (.ne (.var "w") (.lit 0)) 179,   -- 175
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 176
      .assign "r" (.lit 0),   -- 177
      .jmp 180,   -- 178
      .assign "r" (.lit 1),   -- 179
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 180
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 181
      .br (.ne (.var "sn") (.var "ov")) 186,   -- 182
      .assign "ov" (.var "sn"),   -- 183
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 184
      .jmp 182,   -- 185
      .br (.eq (.var "ov") (.lit 1)) 189,   -- 186
      .prim "vnode_release(dir)",   -- 187
      .jmp 189,   -- 188
      .br (.ne (.var "r") (.lit 0)) 192,   -- 189
      .jmp 212,   -- 190
      .jmp 192,   -- 191
      .choose "m" (.lit 3),   -- 192
      .br (.ne (.var "m") (.sym "NULL" 0)) 212,   -- 193
      .load "x" (Ref.at "mroot" (.var "m")),   -- 194
      .br (.ne (.var "x") (.sym "NULL" 0)) 198,   -- 195
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 196
      .jmp 198,   -- 197
      .assign "c" (.var "x"),   -- 198
      .br (.ne (.var "c") (.sym "NULL" 0)) 211,   -- 199
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 200
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 201
      .br (.ne (.var "sn") (.var "ov")) 206,   -- 202
      .assign "ov" (.var "sn"),   -- 203
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 204
      .jmp 202,   -- 205
      .br (.eq (.var "ov") (.lit 1)) 209,   -- 206
      .prim "vnode_release(w)",   -- 207
      .jmp 209,   -- 208
      .assign "w" (.var "c"),   -- 209
      .jmp 211,   -- 210
      .jmp 212,   -- 211
      .br (.ne (.var "r") (.lit 0)) 224,   -- 212
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 213
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 214
      .br (.ne (.var "sn") (.var "ov")) 219,   -- 215
      .assign "ov" (.var "sn"),   -- 216
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 217
      .jmp 215,   -- 218
      .br (.eq (.var "ov") (.lit 1)) 222,   -- 219
      .prim "vnode_release(cur)",   -- 220
      .jmp 222,   -- 221
      .jmp 278,   -- 222
      .jmp 224,   -- 223
      .choose "fol" (.lit 2),   -- 224
      .br (.ne (.var "fol") (.lit 0)) 267,   -- 225
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 226
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 249,   -- 227
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 228
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 229
      .br (.ne (.var "sn") (.var "ov")) 234,   -- 230
      .assign "ov" (.var "sn"),   -- 231
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 232
      .jmp 230,   -- 233
      .br (.eq (.var "ov") (.lit 1)) 237,   -- 234
      .prim "vnode_release(w)",   -- 235
      .jmp 237,   -- 236
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 237
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 238
      .br (.ne (.var "sn") (.var "ov")) 243,   -- 239
      .assign "ov" (.var "sn"),   -- 240
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 241
      .jmp 239,   -- 242
      .br (.eq (.var "ov") (.lit 1)) 246,   -- 243
      .prim "vnode_release(cur)",   -- 244
      .jmp 246,   -- 245
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 246
      .jmp 278,   -- 247
      .jmp 249,   -- 248
      .br (.lt (.lit 3) (.var "w")) 251,   -- 249
      .jmp 249,   -- 250
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 251
      .choose "wk" (.lit 2),   -- 252
      .br (.ne (.var "wk") (.lit 0)) 266,   -- 253
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 254
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 255
      .br (.ne (.var "sn") (.var "ov")) 260,   -- 256
      .assign "ov" (.var "sn"),   -- 257
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 258
      .jmp 256,   -- 259
      .br (.eq (.var "ov") (.lit 1)) 263,   -- 260
      .prim "vnode_release(cur)",   -- 261
      .jmp 263,   -- 262
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 263
      .assign "cur" (.var "root"),   -- 264
      .jmp 266,   -- 265
      .jmp 277,   -- 266
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 267
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 268
      .br (.ne (.var "sn") (.var "ov")) 273,   -- 269
      .assign "ov" (.var "sn"),   -- 270
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 271
      .jmp 269,   -- 272
      .br (.eq (.var "ov") (.lit 1)) 276,   -- 273
      .prim "vnode_release(cur)",   -- 274
      .jmp 276,   -- 275
      .assign "cur" (.var "w"),   -- 276
      .jmp 64,   -- 277
      .br .tt 299,   -- 278
      .choose "lnk" (.lit 4),   -- 279
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 280
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 285,   -- 281
      .choose "lnk" (.lit 4),   -- 282
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 283
      .jmp 281,   -- 284
      .assign "stk" (.var "sq"),   -- 285
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 289,   -- 286
      .jmp 299,   -- 287
      .jmp 289,   -- 288
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 289
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 290
      .br (.ne (.var "sn") (.var "ov")) 295,   -- 291
      .assign "ov" (.var "sn"),   -- 292
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 293
      .jmp 291,   -- 294
      .br (.eq (.var "ov") (.lit 1)) 298,   -- 295
      .prim "vnode_release(lnk)",   -- 296
      .jmp 298,   -- 297
      .jmp 278,   -- 298
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 299
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 300
      .br (.ne (.var "sn") (.var "ov")) 305,   -- 301
      .assign "ov" (.var "sn"),   -- 302
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 303
      .jmp 301,   -- 304
      .br (.eq (.var "ov") (.lit 1)) 308,   -- 305
      .prim "vnode_release(root)",   -- 306
      .jmp 308,   -- 307
      .jmp 310,   -- 308
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 309
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 310
      .assign "t_" (.lit 0),   -- 311
      .br (.eq (.var "r") (.lit 0)) 315,   -- 312
      .assign "hv" (.var "w"),   -- 313
      .jmp 315,   -- 314
      .assign "h_" (.lit 0),   -- 315
      .assign "h_" (.lit 0),   -- 316
      .assign "h_" (.lit 0),   -- 317
      .jmp 396,   -- 318
      .assign "op" (.lit 7),   -- 319
      .br (.eq (.var "hf") (.lit 0)) 331,   -- 320
      .choose "mf" (.lit 3),   -- 321
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 322
      .load "e" (Ref.at "fext" (.var "mf")),   -- 323
      .br (.ne (.var "e") (.lit 0)) 330,   -- 324
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 325
      .br (.eq (.var "ok") (.var "e")) 329,   -- 326
      .assign "hf" (.var "mf"),   -- 327
      .jmp 329,   -- 328
      .jmp 330,   -- 329
      .jmp 331,   -- 330
      .assign "h_" (.lit 0),   -- 331
      .assign "h_" (.lit 0),   -- 332
      .assign "h_" (.lit 0),   -- 333
      .assign "op" (.lit 6),   -- 334
      .br (.ne (.var "hf") (.lit 0)) 340,   -- 335
      .assign "f" (.var "hf"),   -- 336
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 337
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 338
      .jmp 340,   -- 339
      .assign "h_" (.lit 0),   -- 340
      .assign "h_" (.lit 0),   -- 341
      .assign "h_" (.lit 0),   -- 342
      .assign "cf" (.var "hf"),   -- 343
      .br (.eq (.var "cf") (.sym "NULL" 0)) 347,   -- 344
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 345
      .jmp 396,   -- 346
      .assign "op" (.lit 9),   -- 347
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 356,   -- 348
      .assign "f" (.var "hf"),   -- 349
      .load "x" (Ref.at "fv" (.var "f")),   -- 350
      .br (.ne (.var "x") (.sym "NULL" 0)) 354,   -- 351
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 352
      .jmp 354,   -- 353
      .assign "hv" (.var "x"),   -- 354
      .jmp 356,   -- 355
      .assign "h_" (.lit 0),   -- 356
      .assign "h_" (.lit 0),   -- 357
      .assign "h_" (.lit 0),   -- 358
      .assign "cv" (.var "hv"),   -- 359
      .br (.eq (.var "cv") (.sym "NULL" 0)) 363,   -- 360
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 361
      .jmp 365,   -- 362
      .assign "cr" (.lit 0),   -- 363
      .assign "g_" (.lit 0),   -- 364
      .assign "op" (.lit 8),   -- 365
      .br (.ne (.var "hf") (.lit 0)) 393,   -- 366
      .assign "f" (.var "hf"),   -- 367
      .assign "hf" (.lit 0),   -- 368
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 369
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 370
      .br (.ne (.var "sn") (.var "ov")) 375,   -- 371
      .assign "ov" (.var "sn"),   -- 372
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 373
      .jmp 371,   -- 374
      .br (.ne (.var "ov") (.lit 1)) 378,   -- 375
      .jmp 392,   -- 376
      .jmp 378,   -- 377
      .prim "file_release(f)",   -- 378
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 379
      .br (.ne (.var "x") (.sym "NULL" 0)) 391,   -- 380
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 381
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 382
      .br (.ne (.var "sn") (.var "ov")) 387,   -- 383
      .assign "ov" (.var "sn"),   -- 384
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 385
      .jmp 383,   -- 386
      .br (.eq (.var "ov") (.lit 1)) 390,   -- 387
      .prim "vnode_release(x)",   -- 388
      .jmp 390,   -- 389
      .jmp 391,   -- 390
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 391
      .jmp 393,   -- 392
      .assign "h_" (.lit 0),   -- 393
      .assign "h_" (.lit 0),   -- 394
      .assign "h_" (.lit 0),   -- 395
      .jmp 1116,   -- 396
      .choose "b" (.lit 2),   -- 397
      .br (.ne (.var "b") (.lit 0)) 700,   -- 398
      .assign "op" (.lit 13),   -- 399
      .assign "ls" (.var "hv"),   -- 400
      .assign "lk" (.lit 0),   -- 401
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 417,   -- 402
      .choose "root" (.lit 4),   -- 403
      .br (.ne (.var "root") (.lit 0)) 407,   -- 404
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 405
      .jmp 407,   -- 406
      .br (.ne (.var "root") (.sym "NULL" 0)) 416,   -- 407
      .br (.ne (.var "ls") (.sym "NULL" 0)) 412,   -- 408
      .assign "start" (.var "ls"),   -- 409
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 410
      .jmp 415,   -- 411
      .choose "start" (.lit 3),   -- 412
      .assign "start" (.add (.var "start") (.lit 1)),   -- 413
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 414
      .jmp 416,   -- 415
      .jmp 427,   -- 416
      .choose "m" (.lit 3),   -- 417
      .load "x" (Ref.at "mroot" (.var "m")),   -- 418
      .br (.ne (.var "x") (.sym "NULL" 0)) 422,   -- 419
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 420
      .jmp 422,   -- 421
      .assign "root" (.var "x"),   -- 422
      .br (.ne (.var "root") (.sym "NULL" 0)) 427,   -- 423
      .assign "start" (.var "root"),   -- 424
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 425
      .jmp 427,   -- 426
      .br (.ne (.var "root") (.sym "NULL" 0)) 690,   -- 427
      .assign "stk" (.lit 0),   -- 428
      .assign "cur" (.var "start"),   -- 429
      .assign "nl" (.lit 0),   -- 430
      .choose "wk" (.lit 2),   -- 431
      .br (.ne (.var "wk") (.lit 0)) 445,   -- 432
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 433
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 434
      .br (.ne (.var "sn") (.var "ov")) 439,   -- 435
      .assign "ov" (.var "sn"),   -- 436
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 437
      .jmp 435,   -- 438
      .br (.eq (.var "ov") (.lit 1)) 442,   -- 439
      .prim "vnode_release(cur)",   -- 440
      .jmp 442,   -- 441
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 442
      .assign "cur" (.var "root"),   -- 443
      .jmp 445,   -- 444
      .br .tt 659,   -- 445
      .choose "wk" (.lit 5),   -- 446
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 484,   -- 447
      .choose "lnk" (.lit 4),   -- 448
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 449
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 454,   -- 450
      .choose "lnk" (.lit 4),   -- 451
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 452
      .jmp 450,   -- 453
      .assign "stk" (.var "sq"),   -- 454
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 474,   -- 455
      .choose "nd" (.lit 2),   -- 456
      .br (.ne (.var "nd") (.lit 0)) 470,   -- 457
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 458
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 459
      .br (.ne (.var "sn") (.var "ov")) 464,   -- 460
      .assign "ov" (.var "sn"),   -- 461
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 462
      .jmp 460,   -- 463
      .br (.eq (.var "ov") (.lit 1)) 467,   -- 464
      .prim "vnode_release(cur)",   -- 465
      .jmp 467,   -- 466
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 467
      .jmp 659,   -- 468
      .jmp 473,   -- 469
      .assign "w" (.var "cur"),   -- 470
      .assign "r" (.lit 0),   -- 471
      .jmp 659,   -- 472
      .jmp 483,   -- 473
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 474
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 475
      .br (.ne (.var "sn") (.var "ov")) 480,   -- 476
      .assign "ov" (.var "sn"),   -- 477
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 478
      .jmp 476,   -- 479
      .br (.eq (.var "ov") (.lit 1)) 483,   -- 480
      .prim "vnode_release(lnk)",   -- 481
      .jmp 483,   -- 482
      .jmp 658,   -- 483
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 497,   -- 484
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 485
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 486
      .br (.ne (.var "sn") (.var "ov")) 491,   -- 487
      .assign "ov" (.var "sn"),   -- 488
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 489
      .jmp 487,   -- 490
      .br (.eq (.var "ov") (.lit 1)) 494,   -- 491
      .prim "vnode_release(cur)",   -- 492
      .jmp 494,   -- 493
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 494
      .jmp 659,   -- 495
      .jmp 497,   -- 496
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 510,   -- 497
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 498
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 499
      .br (.ne (.var "sn") (.var "ov")) 504,   -- 500
      .assign "ov" (.var "sn"),   -- 501
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 502
      .jmp 500,   -- 503
      .br (.eq (.var "ov") (.lit 1)) 507,   -- 504
      .prim "vnode_release(cur)",   -- 505
      .jmp 507,   -- 506
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 507
      .jmp 659,   -- 508
      .jmp 510,   -- 509
      .assign "dir" (.var "cur"),   -- 510
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 511
      .choose "sk" (.lit 4),   -- 512
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 526,   -- 513
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 514
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 515
      .br (.ne (.var "sn") (.var "ov")) 520,   -- 516
      .assign "ov" (.var "sn"),   -- 517
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 518
      .jmp 516,   -- 519
      .br (.eq (.var "ov") (.lit 1)) 523,   -- 520
      .prim "vnode_release(dir)",   -- 521
      .jmp 523,   -- 522
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 523
      .jmp 593,   -- 524
      .jmp 526,   -- 525
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 531,   -- 526
      .assign "w" (.var "dir"),   -- 527
      .assign "r" (.lit 0),   -- 528
      .jmp 593,   -- 529
      .jmp 531,   -- 530
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 555,   -- 531
      .choose "m" (.lit 3),   -- 532
      .br (.ne (.var "m") (.sym "NULL" 0)) 554,   -- 533
      .load "x" (Ref.at "mcov" (.var "m")),   -- 534
      .br (.ne (.var "x") (.sym "NULL" 0)) 538,   -- 535
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 536
      .jmp 538,   -- 537
      .assign "c" (.var "x"),   -- 538
      .br (.ne (.var "c") (.sym "NULL" 0)) 552,   -- 539
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 540
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 541
      .br (.ne (.var "sn") (.var "ov")) 546,   -- 542
      .assign "ov" (.var "sn"),   -- 543
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 544
      .jmp 542,   -- 545
      .br (.eq (.var "ov") (.lit 1)) 549,   -- 546
      .prim "vnode_release(dir)",   -- 547
      .jmp 549,   -- 548
      .assign "dir" (.var "c"),   -- 549
      .choose "m" (.lit 3),   -- 550
      .jmp 553,   -- 551
      .assign "m" (.sym "NULL" 0),   -- 552
      .jmp 533,   -- 553
      .jmp 555,   -- 554
      .choose "w" (.lit 4),   -- 555
      .br (.ne (.var "w") (.lit 0)) 560,   -- 556
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 557
      .assign "r" (.lit 0),   -- 558
      .jmp 561,   -- 559
      .assign "r" (.lit 1),   -- 560
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 561
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 562
      .br (.ne (.var "sn") (.var "ov")) 567,   -- 563
      .assign "ov" (.var "sn"),   -- 564
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 565
      .jmp 563,   -- 566
      .br (.eq (.var "ov") (.lit 1)) 570,   -- 567
      .prim "vnode_release(dir)",   -- 568
      .jmp 570,   -- 569
      .br (.ne (.var "r") (.lit 0)) 573,   -- 570
      .jmp 593,   -- 571
      .jmp 573,   -- 572
      .choose "m" (.lit 3),   -- 573
      .br (.ne (.var "m") (.sym "NULL" 0)) 593,   -- 574
      .load "x" (Ref.at "mroot" (.var "m")),   -- 575
      .br (.ne (.var "x") (.sym "NULL" 0)) 579,   -- 576
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 577
      .jmp 579,   -- 578
      .assign "c" (.var "x"),   -- 579
      .br (.ne (.var "c") (.sym "NULL" 0)) 592,   -- 580
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 581
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 582
      .br (.ne (.var "sn") (.var "ov")) 587,   -- 583
      .assign "ov" (.var "sn"),   -- 584
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 585
      .jmp 583,   -- 586
      .br (.eq (.var "ov") (.lit 1)) 590,   -- 587
      .prim "vnode_release(w)",   -- 588
      .jmp 590,   -- 589
      .assign "w" (.var "c"),   -- 590
      .jmp 592,   -- 591
      .jmp 593,   -- 592
      .br (.ne (.var "r") (.lit 0)) 605,   -- 593
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 594
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 595
      .br (.ne (.var "sn") (.var "ov")) 600,   -- 596
      .assign "ov" (.var "sn"),   -- 597
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 598
      .jmp 596,   -- 599
      .br (.eq (.var "ov") (.lit 1)) 603,   -- 600
      .prim "vnode_release(cur)",   -- 601
      .jmp 603,   -- 602
      .jmp 659,   -- 603
      .jmp 605,   -- 604
      .choose "fol" (.lit 2),   -- 605
      .br (.ne (.var "fol") (.lit 0)) 648,   -- 606
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 607
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 630,   -- 608
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 609
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 610
      .br (.ne (.var "sn") (.var "ov")) 615,   -- 611
      .assign "ov" (.var "sn"),   -- 612
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 613
      .jmp 611,   -- 614
      .br (.eq (.var "ov") (.lit 1)) 618,   -- 615
      .prim "vnode_release(w)",   -- 616
      .jmp 618,   -- 617
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 618
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 619
      .br (.ne (.var "sn") (.var "ov")) 624,   -- 620
      .assign "ov" (.var "sn"),   -- 621
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 622
      .jmp 620,   -- 623
      .br (.eq (.var "ov") (.lit 1)) 627,   -- 624
      .prim "vnode_release(cur)",   -- 625
      .jmp 627,   -- 626
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 627
      .jmp 659,   -- 628
      .jmp 630,   -- 629
      .br (.lt (.lit 3) (.var "w")) 632,   -- 630
      .jmp 630,   -- 631
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 632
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
      .jmp 658,   -- 647
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 648
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 649
      .br (.ne (.var "sn") (.var "ov")) 654,   -- 650
      .assign "ov" (.var "sn"),   -- 651
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 652
      .jmp 650,   -- 653
      .br (.eq (.var "ov") (.lit 1)) 657,   -- 654
      .prim "vnode_release(cur)",   -- 655
      .jmp 657,   -- 656
      .assign "cur" (.var "w"),   -- 657
      .jmp 445,   -- 658
      .br .tt 680,   -- 659
      .choose "lnk" (.lit 4),   -- 660
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 661
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 666,   -- 662
      .choose "lnk" (.lit 4),   -- 663
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 664
      .jmp 662,   -- 665
      .assign "stk" (.var "sq"),   -- 666
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 670,   -- 667
      .jmp 680,   -- 668
      .jmp 670,   -- 669
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 670
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 671
      .br (.ne (.var "sn") (.var "ov")) 676,   -- 672
      .assign "ov" (.var "sn"),   -- 673
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 674
      .jmp 672,   -- 675
      .br (.eq (.var "ov") (.lit 1)) 679,   -- 676
      .prim "vnode_release(lnk)",   -- 677
      .jmp 679,   -- 678
      .jmp 659,   -- 679
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 680
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 681
      .br (.ne (.var "sn") (.var "ov")) 686,   -- 682
      .assign "ov" (.var "sn"),   -- 683
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 684
      .jmp 682,   -- 685
      .br (.eq (.var "ov") (.lit 1)) 689,   -- 686
      .prim "vnode_release(root)",   -- 687
      .jmp 689,   -- 688
      .jmp 691,   -- 689
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 690
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 691
      .assign "t_" (.lit 0),   -- 692
      .br (.eq (.var "r") (.lit 0)) 696,   -- 693
      .assign "hv" (.var "w"),   -- 694
      .jmp 696,   -- 695
      .assign "h_" (.lit 0),   -- 696
      .assign "h_" (.lit 0),   -- 697
      .assign "h_" (.lit 0),   -- 698
      .jmp 1116,   -- 699
      .assign "g_" (.lit 0),   -- 700
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 704,   -- 701
      .assign "cr" (.lit 0),   -- 702
      .jmp 802,   -- 703
      .assign "op" (.lit 7),   -- 704
      .br (.eq (.var "hf") (.lit 0)) 716,   -- 705
      .choose "mf" (.lit 3),   -- 706
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 707
      .load "e" (Ref.at "fext" (.var "mf")),   -- 708
      .br (.ne (.var "e") (.lit 0)) 715,   -- 709
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 710
      .br (.eq (.var "ok") (.var "e")) 714,   -- 711
      .assign "hf" (.var "mf"),   -- 712
      .jmp 714,   -- 713
      .jmp 715,   -- 714
      .jmp 716,   -- 715
      .assign "h_" (.lit 0),   -- 716
      .assign "h_" (.lit 0),   -- 717
      .assign "h_" (.lit 0),   -- 718
      .assign "op" (.lit 6),   -- 719
      .br (.ne (.var "hf") (.lit 0)) 725,   -- 720
      .assign "f" (.var "hf"),   -- 721
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 722
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 723
      .jmp 725,   -- 724
      .assign "h_" (.lit 0),   -- 725
      .assign "h_" (.lit 0),   -- 726
      .assign "h_" (.lit 0),   -- 727
      .assign "cf" (.var "hf"),   -- 728
      .br (.eq (.var "cf") (.sym "NULL" 0)) 732,   -- 729
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 730
      .jmp 802,   -- 731
      .assign "cr" (.lit 0),   -- 732
      .assign "op" (.lit 9),   -- 733
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 742,   -- 734
      .assign "f" (.var "hf"),   -- 735
      .load "x" (Ref.at "fv" (.var "f")),   -- 736
      .br (.ne (.var "x") (.sym "NULL" 0)) 740,   -- 737
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 738
      .jmp 740,   -- 739
      .assign "hv" (.var "x"),   -- 740
      .jmp 742,   -- 741
      .assign "h_" (.lit 0),   -- 742
      .assign "h_" (.lit 0),   -- 743
      .assign "h_" (.lit 0),   -- 744
      .assign "cv" (.var "hv"),   -- 745
      .br (.eq (.var "cv") (.sym "NULL" 0)) 749,   -- 746
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 747
      .jmp 771,   -- 748
      .choose "d" (.lit 2),   -- 749
      .br (.eq (.var "d") (.lit 0)) 770,   -- 750
      .assign "op" (.lit 3),   -- 751
      .br (.ne (.var "hv") (.lit 0)) 765,   -- 752
      .assign "v" (.var "hv"),   -- 753
      .assign "hv" (.lit 0),   -- 754
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 755
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 756
      .br (.ne (.var "sn") (.var "ov")) 761,   -- 757
      .assign "ov" (.var "sn"),   -- 758
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 759
      .jmp 757,   -- 760
      .br (.eq (.var "ov") (.lit 1)) 764,   -- 761
      .prim "vnode_release(v)",   -- 762
      .jmp 764,   -- 763
      .jmp 765,   -- 764
      .assign "h_" (.lit 0),   -- 765
      .assign "h_" (.lit 0),   -- 766
      .assign "h_" (.lit 0),   -- 767
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 768
      .jmp 771,   -- 769
      .assign "g_" (.lit 0),   -- 770
      .assign "op" (.lit 8),   -- 771
      .br (.ne (.var "hf") (.lit 0)) 799,   -- 772
      .assign "f" (.var "hf"),   -- 773
      .assign "hf" (.lit 0),   -- 774
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 775
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 776
      .br (.ne (.var "sn") (.var "ov")) 781,   -- 777
      .assign "ov" (.var "sn"),   -- 778
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 779
      .jmp 777,   -- 780
      .br (.ne (.var "ov") (.lit 1)) 784,   -- 781
      .jmp 798,   -- 782
      .jmp 784,   -- 783
      .prim "file_release(f)",   -- 784
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 785
      .br (.ne (.var "x") (.sym "NULL" 0)) 797,   -- 786
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 787
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 788
      .br (.ne (.var "sn") (.var "ov")) 793,   -- 789
      .assign "ov" (.var "sn"),   -- 790
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 791
      .jmp 789,   -- 792
      .br (.eq (.var "ov") (.lit 1)) 796,   -- 793
      .prim "vnode_release(x)",   -- 794
      .jmp 796,   -- 795
      .jmp 797,   -- 796
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 797
      .jmp 799,   -- 798
      .assign "h_" (.lit 0),   -- 799
      .assign "h_" (.lit 0),   -- 800
      .assign "h_" (.lit 0),   -- 801
      .br (.eq (.var "cr") (.lit 0)) 1116,   -- 802
      .assign "op" (.lit 13),   -- 803
      .assign "ls" (.var "hv"),   -- 804
      .assign "lk" (.lit 0),   -- 805
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 821,   -- 806
      .choose "root" (.lit 4),   -- 807
      .br (.ne (.var "root") (.lit 0)) 811,   -- 808
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 809
      .jmp 811,   -- 810
      .br (.ne (.var "root") (.sym "NULL" 0)) 820,   -- 811
      .br (.ne (.var "ls") (.sym "NULL" 0)) 816,   -- 812
      .assign "start" (.var "ls"),   -- 813
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 814
      .jmp 819,   -- 815
      .choose "start" (.lit 3),   -- 816
      .assign "start" (.add (.var "start") (.lit 1)),   -- 817
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 818
      .jmp 820,   -- 819
      .jmp 831,   -- 820
      .choose "m" (.lit 3),   -- 821
      .load "x" (Ref.at "mroot" (.var "m")),   -- 822
      .br (.ne (.var "x") (.sym "NULL" 0)) 826,   -- 823
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 824
      .jmp 826,   -- 825
      .assign "root" (.var "x"),   -- 826
      .br (.ne (.var "root") (.sym "NULL" 0)) 831,   -- 827
      .assign "start" (.var "root"),   -- 828
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 829
      .jmp 831,   -- 830
      .br (.ne (.var "root") (.sym "NULL" 0)) 1094,   -- 831
      .assign "stk" (.lit 0),   -- 832
      .assign "cur" (.var "start"),   -- 833
      .assign "nl" (.lit 0),   -- 834
      .choose "wk" (.lit 2),   -- 835
      .br (.ne (.var "wk") (.lit 0)) 849,   -- 836
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 837
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 838
      .br (.ne (.var "sn") (.var "ov")) 843,   -- 839
      .assign "ov" (.var "sn"),   -- 840
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 841
      .jmp 839,   -- 842
      .br (.eq (.var "ov") (.lit 1)) 846,   -- 843
      .prim "vnode_release(cur)",   -- 844
      .jmp 846,   -- 845
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 846
      .assign "cur" (.var "root"),   -- 847
      .jmp 849,   -- 848
      .br .tt 1063,   -- 849
      .choose "wk" (.lit 5),   -- 850
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 888,   -- 851
      .choose "lnk" (.lit 4),   -- 852
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 853
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 858,   -- 854
      .choose "lnk" (.lit 4),   -- 855
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 856
      .jmp 854,   -- 857
      .assign "stk" (.var "sq"),   -- 858
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 878,   -- 859
      .choose "nd" (.lit 2),   -- 860
      .br (.ne (.var "nd") (.lit 0)) 874,   -- 861
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 862
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 863
      .br (.ne (.var "sn") (.var "ov")) 868,   -- 864
      .assign "ov" (.var "sn"),   -- 865
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 866
      .jmp 864,   -- 867
      .br (.eq (.var "ov") (.lit 1)) 871,   -- 868
      .prim "vnode_release(cur)",   -- 869
      .jmp 871,   -- 870
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 871
      .jmp 1063,   -- 872
      .jmp 877,   -- 873
      .assign "w" (.var "cur"),   -- 874
      .assign "r" (.lit 0),   -- 875
      .jmp 1063,   -- 876
      .jmp 887,   -- 877
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 878
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 879
      .br (.ne (.var "sn") (.var "ov")) 884,   -- 880
      .assign "ov" (.var "sn"),   -- 881
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 882
      .jmp 880,   -- 883
      .br (.eq (.var "ov") (.lit 1)) 887,   -- 884
      .prim "vnode_release(lnk)",   -- 885
      .jmp 887,   -- 886
      .jmp 1062,   -- 887
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 901,   -- 888
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 889
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 890
      .br (.ne (.var "sn") (.var "ov")) 895,   -- 891
      .assign "ov" (.var "sn"),   -- 892
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 893
      .jmp 891,   -- 894
      .br (.eq (.var "ov") (.lit 1)) 898,   -- 895
      .prim "vnode_release(cur)",   -- 896
      .jmp 898,   -- 897
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 898
      .jmp 1063,   -- 899
      .jmp 901,   -- 900
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 914,   -- 901
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 902
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 903
      .br (.ne (.var "sn") (.var "ov")) 908,   -- 904
      .assign "ov" (.var "sn"),   -- 905
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 906
      .jmp 904,   -- 907
      .br (.eq (.var "ov") (.lit 1)) 911,   -- 908
      .prim "vnode_release(cur)",   -- 909
      .jmp 911,   -- 910
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 911
      .jmp 1063,   -- 912
      .jmp 914,   -- 913
      .assign "dir" (.var "cur"),   -- 914
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 915
      .choose "sk" (.lit 4),   -- 916
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 930,   -- 917
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 918
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 919
      .br (.ne (.var "sn") (.var "ov")) 924,   -- 920
      .assign "ov" (.var "sn"),   -- 921
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 922
      .jmp 920,   -- 923
      .br (.eq (.var "ov") (.lit 1)) 927,   -- 924
      .prim "vnode_release(dir)",   -- 925
      .jmp 927,   -- 926
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 927
      .jmp 997,   -- 928
      .jmp 930,   -- 929
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 935,   -- 930
      .assign "w" (.var "dir"),   -- 931
      .assign "r" (.lit 0),   -- 932
      .jmp 997,   -- 933
      .jmp 935,   -- 934
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 959,   -- 935
      .choose "m" (.lit 3),   -- 936
      .br (.ne (.var "m") (.sym "NULL" 0)) 958,   -- 937
      .load "x" (Ref.at "mcov" (.var "m")),   -- 938
      .br (.ne (.var "x") (.sym "NULL" 0)) 942,   -- 939
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 940
      .jmp 942,   -- 941
      .assign "c" (.var "x"),   -- 942
      .br (.ne (.var "c") (.sym "NULL" 0)) 956,   -- 943
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 944
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 945
      .br (.ne (.var "sn") (.var "ov")) 950,   -- 946
      .assign "ov" (.var "sn"),   -- 947
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 948
      .jmp 946,   -- 949
      .br (.eq (.var "ov") (.lit 1)) 953,   -- 950
      .prim "vnode_release(dir)",   -- 951
      .jmp 953,   -- 952
      .assign "dir" (.var "c"),   -- 953
      .choose "m" (.lit 3),   -- 954
      .jmp 957,   -- 955
      .assign "m" (.sym "NULL" 0),   -- 956
      .jmp 937,   -- 957
      .jmp 959,   -- 958
      .choose "w" (.lit 4),   -- 959
      .br (.ne (.var "w") (.lit 0)) 964,   -- 960
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 961
      .assign "r" (.lit 0),   -- 962
      .jmp 965,   -- 963
      .assign "r" (.lit 1),   -- 964
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 965
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 966
      .br (.ne (.var "sn") (.var "ov")) 971,   -- 967
      .assign "ov" (.var "sn"),   -- 968
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 969
      .jmp 967,   -- 970
      .br (.eq (.var "ov") (.lit 1)) 974,   -- 971
      .prim "vnode_release(dir)",   -- 972
      .jmp 974,   -- 973
      .br (.ne (.var "r") (.lit 0)) 977,   -- 974
      .jmp 997,   -- 975
      .jmp 977,   -- 976
      .choose "m" (.lit 3),   -- 977
      .br (.ne (.var "m") (.sym "NULL" 0)) 997,   -- 978
      .load "x" (Ref.at "mroot" (.var "m")),   -- 979
      .br (.ne (.var "x") (.sym "NULL" 0)) 983,   -- 980
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 981
      .jmp 983,   -- 982
      .assign "c" (.var "x"),   -- 983
      .br (.ne (.var "c") (.sym "NULL" 0)) 996,   -- 984
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 985
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 986
      .br (.ne (.var "sn") (.var "ov")) 991,   -- 987
      .assign "ov" (.var "sn"),   -- 988
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 989
      .jmp 987,   -- 990
      .br (.eq (.var "ov") (.lit 1)) 994,   -- 991
      .prim "vnode_release(w)",   -- 992
      .jmp 994,   -- 993
      .assign "w" (.var "c"),   -- 994
      .jmp 996,   -- 995
      .jmp 997,   -- 996
      .br (.ne (.var "r") (.lit 0)) 1009,   -- 997
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 998
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 999
      .br (.ne (.var "sn") (.var "ov")) 1004,   -- 1000
      .assign "ov" (.var "sn"),   -- 1001
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1002
      .jmp 1000,   -- 1003
      .br (.eq (.var "ov") (.lit 1)) 1007,   -- 1004
      .prim "vnode_release(cur)",   -- 1005
      .jmp 1007,   -- 1006
      .jmp 1063,   -- 1007
      .jmp 1009,   -- 1008
      .choose "fol" (.lit 2),   -- 1009
      .br (.ne (.var "fol") (.lit 0)) 1052,   -- 1010
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 1011
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 1034,   -- 1012
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1013
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1014
      .br (.ne (.var "sn") (.var "ov")) 1019,   -- 1015
      .assign "ov" (.var "sn"),   -- 1016
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1017
      .jmp 1015,   -- 1018
      .br (.eq (.var "ov") (.lit 1)) 1022,   -- 1019
      .prim "vnode_release(w)",   -- 1020
      .jmp 1022,   -- 1021
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1022
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1023
      .br (.ne (.var "sn") (.var "ov")) 1028,   -- 1024
      .assign "ov" (.var "sn"),   -- 1025
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1026
      .jmp 1024,   -- 1027
      .br (.eq (.var "ov") (.lit 1)) 1031,   -- 1028
      .prim "vnode_release(cur)",   -- 1029
      .jmp 1031,   -- 1030
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 1031
      .jmp 1063,   -- 1032
      .jmp 1034,   -- 1033
      .br (.lt (.lit 3) (.var "w")) 1036,   -- 1034
      .jmp 1034,   -- 1035
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 1036
      .choose "wk" (.lit 2),   -- 1037
      .br (.ne (.var "wk") (.lit 0)) 1051,   -- 1038
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1039
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1040
      .br (.ne (.var "sn") (.var "ov")) 1045,   -- 1041
      .assign "ov" (.var "sn"),   -- 1042
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1043
      .jmp 1041,   -- 1044
      .br (.eq (.var "ov") (.lit 1)) 1048,   -- 1045
      .prim "vnode_release(cur)",   -- 1046
      .jmp 1048,   -- 1047
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1048
      .assign "cur" (.var "root"),   -- 1049
      .jmp 1051,   -- 1050
      .jmp 1062,   -- 1051
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1052
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1053
      .br (.ne (.var "sn") (.var "ov")) 1058,   -- 1054
      .assign "ov" (.var "sn"),   -- 1055
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1056
      .jmp 1054,   -- 1057
      .br (.eq (.var "ov") (.lit 1)) 1061,   -- 1058
      .prim "vnode_release(cur)",   -- 1059
      .jmp 1061,   -- 1060
      .assign "cur" (.var "w"),   -- 1061
      .jmp 849,   -- 1062
      .br .tt 1084,   -- 1063
      .choose "lnk" (.lit 4),   -- 1064
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1065
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 1070,   -- 1066
      .choose "lnk" (.lit 4),   -- 1067
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1068
      .jmp 1066,   -- 1069
      .assign "stk" (.var "sq"),   -- 1070
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 1074,   -- 1071
      .jmp 1084,   -- 1072
      .jmp 1074,   -- 1073
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 1074
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1075
      .br (.ne (.var "sn") (.var "ov")) 1080,   -- 1076
      .assign "ov" (.var "sn"),   -- 1077
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1078
      .jmp 1076,   -- 1079
      .br (.eq (.var "ov") (.lit 1)) 1083,   -- 1080
      .prim "vnode_release(lnk)",   -- 1081
      .jmp 1083,   -- 1082
      .jmp 1063,   -- 1083
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1084
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1085
      .br (.ne (.var "sn") (.var "ov")) 1090,   -- 1086
      .assign "ov" (.var "sn"),   -- 1087
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1088
      .jmp 1086,   -- 1089
      .br (.eq (.var "ov") (.lit 1)) 1093,   -- 1090
      .prim "vnode_release(root)",   -- 1091
      .jmp 1093,   -- 1092
      .jmp 1095,   -- 1093
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1094
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1095
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1109,   -- 1096
      .assign "v" (.var "hv"),   -- 1097
      .assign "hv" (.lit 0),   -- 1098
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1099
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1100
      .br (.ne (.var "sn") (.var "ov")) 1105,   -- 1101
      .assign "ov" (.var "sn"),   -- 1102
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1103
      .jmp 1101,   -- 1104
      .br (.eq (.var "ov") (.lit 1)) 1108,   -- 1105
      .prim "vnode_release(v)",   -- 1106
      .jmp 1108,   -- 1107
      .jmp 1109,   -- 1108
      .br (.eq (.var "r") (.lit 0)) 1112,   -- 1109
      .assign "hv" (.var "w"),   -- 1110
      .jmp 1112,   -- 1111
      .assign "h_" (.lit 0),   -- 1112
      .assign "h_" (.lit 0),   -- 1113
      .assign "h_" (.lit 0),   -- 1114
      .jmp 1116,   -- 1115
      .assign "cv" (.var "hv"),   -- 1116
      .br (.ne (.var "cv") (.sym "NULL" 0)) 1137,   -- 1117
      .choose "cr" (.lit 18446744073709551616),   -- 1118
      .assign "op" (.lit 3),   -- 1119
      .br (.ne (.var "hv") (.lit 0)) 1133,   -- 1120
      .assign "v" (.var "hv"),   -- 1121
      .assign "hv" (.lit 0),   -- 1122
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1123
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1124
      .br (.ne (.var "sn") (.var "ov")) 1129,   -- 1125
      .assign "ov" (.var "sn"),   -- 1126
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1127
      .jmp 1125,   -- 1128
      .br (.eq (.var "ov") (.lit 1)) 1132,   -- 1129
      .prim "vnode_release(v)",   -- 1130
      .jmp 1132,   -- 1131
      .jmp 1133,   -- 1132
      .assign "h_" (.lit 0),   -- 1133
      .assign "h_" (.lit 0),   -- 1134
      .assign "h_" (.lit 0),   -- 1135
      .jmp 1137,   -- 1136
      .jmp 5461,   -- 1137
      .br (.eq (.var "kind") (.lit 1)) 2270,   -- 1138
      .choose "cok" (.lit 2),   -- 1139
      .br (.eq (.var "cok") (.lit 0)) 1143,   -- 1140
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1141
      .jmp 2269,   -- 1142
      .choose "ce" (.lit 2),   -- 1143
      .br (.ne (.var "ce") (.lit 0)) 1529,   -- 1144
      .choose "a" (.lit 2),   -- 1145
      .br (.eq (.var "a") (.lit 0)) 1149,   -- 1146
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1147
      .jmp 1528,   -- 1148
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1451,   -- 1149
      .assign "op" (.lit 13),   -- 1150
      .assign "ls" (.var "hv"),   -- 1151
      .assign "lk" (.lit 0),   -- 1152
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 1168,   -- 1153
      .choose "root" (.lit 4),   -- 1154
      .br (.ne (.var "root") (.lit 0)) 1158,   -- 1155
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1156
      .jmp 1158,   -- 1157
      .br (.ne (.var "root") (.sym "NULL" 0)) 1167,   -- 1158
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1163,   -- 1159
      .assign "start" (.var "ls"),   -- 1160
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1161
      .jmp 1166,   -- 1162
      .choose "start" (.lit 3),   -- 1163
      .assign "start" (.add (.var "start") (.lit 1)),   -- 1164
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1165
      .jmp 1167,   -- 1166
      .jmp 1178,   -- 1167
      .choose "m" (.lit 3),   -- 1168
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1169
      .br (.ne (.var "x") (.sym "NULL" 0)) 1173,   -- 1170
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1171
      .jmp 1173,   -- 1172
      .assign "root" (.var "x"),   -- 1173
      .br (.ne (.var "root") (.sym "NULL" 0)) 1178,   -- 1174
      .assign "start" (.var "root"),   -- 1175
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1176
      .jmp 1178,   -- 1177
      .br (.ne (.var "root") (.sym "NULL" 0)) 1441,   -- 1178
      .assign "stk" (.lit 0),   -- 1179
      .assign "cur" (.var "start"),   -- 1180
      .assign "nl" (.lit 0),   -- 1181
      .choose "wk" (.lit 2),   -- 1182
      .br (.ne (.var "wk") (.lit 0)) 1196,   -- 1183
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1184
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1185
      .br (.ne (.var "sn") (.var "ov")) 1190,   -- 1186
      .assign "ov" (.var "sn"),   -- 1187
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1188
      .jmp 1186,   -- 1189
      .br (.eq (.var "ov") (.lit 1)) 1193,   -- 1190
      .prim "vnode_release(cur)",   -- 1191
      .jmp 1193,   -- 1192
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1193
      .assign "cur" (.var "root"),   -- 1194
      .jmp 1196,   -- 1195
      .br .tt 1410,   -- 1196
      .choose "wk" (.lit 5),   -- 1197
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 1235,   -- 1198
      .choose "lnk" (.lit 4),   -- 1199
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1200
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 1205,   -- 1201
      .choose "lnk" (.lit 4),   -- 1202
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1203
      .jmp 1201,   -- 1204
      .assign "stk" (.var "sq"),   -- 1205
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 1225,   -- 1206
      .choose "nd" (.lit 2),   -- 1207
      .br (.ne (.var "nd") (.lit 0)) 1221,   -- 1208
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1209
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1210
      .br (.ne (.var "sn") (.var "ov")) 1215,   -- 1211
      .assign "ov" (.var "sn"),   -- 1212
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1213
      .jmp 1211,   -- 1214
      .br (.eq (.var "ov") (.lit 1)) 1218,   -- 1215
      .prim "vnode_release(cur)",   -- 1216
      .jmp 1218,   -- 1217
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1218
      .jmp 1410,   -- 1219
      .jmp 1224,   -- 1220
      .assign "w" (.var "cur"),   -- 1221
      .assign "r" (.lit 0),   -- 1222
      .jmp 1410,   -- 1223
      .jmp 1234,   -- 1224
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 1225
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1226
      .br (.ne (.var "sn") (.var "ov")) 1231,   -- 1227
      .assign "ov" (.var "sn"),   -- 1228
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1229
      .jmp 1227,   -- 1230
      .br (.eq (.var "ov") (.lit 1)) 1234,   -- 1231
      .prim "vnode_release(lnk)",   -- 1232
      .jmp 1234,   -- 1233
      .jmp 1409,   -- 1234
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 1248,   -- 1235
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1236
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1237
      .br (.ne (.var "sn") (.var "ov")) 1242,   -- 1238
      .assign "ov" (.var "sn"),   -- 1239
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1240
      .jmp 1238,   -- 1241
      .br (.eq (.var "ov") (.lit 1)) 1245,   -- 1242
      .prim "vnode_release(cur)",   -- 1243
      .jmp 1245,   -- 1244
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 1245
      .jmp 1410,   -- 1246
      .jmp 1248,   -- 1247
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 1261,   -- 1248
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1249
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1250
      .br (.ne (.var "sn") (.var "ov")) 1255,   -- 1251
      .assign "ov" (.var "sn"),   -- 1252
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1253
      .jmp 1251,   -- 1254
      .br (.eq (.var "ov") (.lit 1)) 1258,   -- 1255
      .prim "vnode_release(cur)",   -- 1256
      .jmp 1258,   -- 1257
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1258
      .jmp 1410,   -- 1259
      .jmp 1261,   -- 1260
      .assign "dir" (.var "cur"),   -- 1261
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 1262
      .choose "sk" (.lit 4),   -- 1263
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 1277,   -- 1264
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1265
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1266
      .br (.ne (.var "sn") (.var "ov")) 1271,   -- 1267
      .assign "ov" (.var "sn"),   -- 1268
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1269
      .jmp 1267,   -- 1270
      .br (.eq (.var "ov") (.lit 1)) 1274,   -- 1271
      .prim "vnode_release(dir)",   -- 1272
      .jmp 1274,   -- 1273
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1274
      .jmp 1344,   -- 1275
      .jmp 1277,   -- 1276
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 1282,   -- 1277
      .assign "w" (.var "dir"),   -- 1278
      .assign "r" (.lit 0),   -- 1279
      .jmp 1344,   -- 1280
      .jmp 1282,   -- 1281
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 1306,   -- 1282
      .choose "m" (.lit 3),   -- 1283
      .br (.ne (.var "m") (.sym "NULL" 0)) 1305,   -- 1284
      .load "x" (Ref.at "mcov" (.var "m")),   -- 1285
      .br (.ne (.var "x") (.sym "NULL" 0)) 1289,   -- 1286
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1287
      .jmp 1289,   -- 1288
      .assign "c" (.var "x"),   -- 1289
      .br (.ne (.var "c") (.sym "NULL" 0)) 1303,   -- 1290
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1291
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1292
      .br (.ne (.var "sn") (.var "ov")) 1297,   -- 1293
      .assign "ov" (.var "sn"),   -- 1294
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1295
      .jmp 1293,   -- 1296
      .br (.eq (.var "ov") (.lit 1)) 1300,   -- 1297
      .prim "vnode_release(dir)",   -- 1298
      .jmp 1300,   -- 1299
      .assign "dir" (.var "c"),   -- 1300
      .choose "m" (.lit 3),   -- 1301
      .jmp 1304,   -- 1302
      .assign "m" (.sym "NULL" 0),   -- 1303
      .jmp 1284,   -- 1304
      .jmp 1306,   -- 1305
      .choose "w" (.lit 4),   -- 1306
      .br (.ne (.var "w") (.lit 0)) 1311,   -- 1307
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 1308
      .assign "r" (.lit 0),   -- 1309
      .jmp 1312,   -- 1310
      .assign "r" (.lit 1),   -- 1311
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1312
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1313
      .br (.ne (.var "sn") (.var "ov")) 1318,   -- 1314
      .assign "ov" (.var "sn"),   -- 1315
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1316
      .jmp 1314,   -- 1317
      .br (.eq (.var "ov") (.lit 1)) 1321,   -- 1318
      .prim "vnode_release(dir)",   -- 1319
      .jmp 1321,   -- 1320
      .br (.ne (.var "r") (.lit 0)) 1324,   -- 1321
      .jmp 1344,   -- 1322
      .jmp 1324,   -- 1323
      .choose "m" (.lit 3),   -- 1324
      .br (.ne (.var "m") (.sym "NULL" 0)) 1344,   -- 1325
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1326
      .br (.ne (.var "x") (.sym "NULL" 0)) 1330,   -- 1327
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1328
      .jmp 1330,   -- 1329
      .assign "c" (.var "x"),   -- 1330
      .br (.ne (.var "c") (.sym "NULL" 0)) 1343,   -- 1331
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1332
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1333
      .br (.ne (.var "sn") (.var "ov")) 1338,   -- 1334
      .assign "ov" (.var "sn"),   -- 1335
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1336
      .jmp 1334,   -- 1337
      .br (.eq (.var "ov") (.lit 1)) 1341,   -- 1338
      .prim "vnode_release(w)",   -- 1339
      .jmp 1341,   -- 1340
      .assign "w" (.var "c"),   -- 1341
      .jmp 1343,   -- 1342
      .jmp 1344,   -- 1343
      .br (.ne (.var "r") (.lit 0)) 1356,   -- 1344
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1345
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1346
      .br (.ne (.var "sn") (.var "ov")) 1351,   -- 1347
      .assign "ov" (.var "sn"),   -- 1348
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1349
      .jmp 1347,   -- 1350
      .br (.eq (.var "ov") (.lit 1)) 1354,   -- 1351
      .prim "vnode_release(cur)",   -- 1352
      .jmp 1354,   -- 1353
      .jmp 1410,   -- 1354
      .jmp 1356,   -- 1355
      .choose "fol" (.lit 2),   -- 1356
      .br (.ne (.var "fol") (.lit 0)) 1399,   -- 1357
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 1358
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 1381,   -- 1359
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1360
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1361
      .br (.ne (.var "sn") (.var "ov")) 1366,   -- 1362
      .assign "ov" (.var "sn"),   -- 1363
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1364
      .jmp 1362,   -- 1365
      .br (.eq (.var "ov") (.lit 1)) 1369,   -- 1366
      .prim "vnode_release(w)",   -- 1367
      .jmp 1369,   -- 1368
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1369
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1370
      .br (.ne (.var "sn") (.var "ov")) 1375,   -- 1371
      .assign "ov" (.var "sn"),   -- 1372
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1373
      .jmp 1371,   -- 1374
      .br (.eq (.var "ov") (.lit 1)) 1378,   -- 1375
      .prim "vnode_release(cur)",   -- 1376
      .jmp 1378,   -- 1377
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 1378
      .jmp 1410,   -- 1379
      .jmp 1381,   -- 1380
      .br (.lt (.lit 3) (.var "w")) 1383,   -- 1381
      .jmp 1381,   -- 1382
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 1383
      .choose "wk" (.lit 2),   -- 1384
      .br (.ne (.var "wk") (.lit 0)) 1398,   -- 1385
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1386
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1387
      .br (.ne (.var "sn") (.var "ov")) 1392,   -- 1388
      .assign "ov" (.var "sn"),   -- 1389
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1390
      .jmp 1388,   -- 1391
      .br (.eq (.var "ov") (.lit 1)) 1395,   -- 1392
      .prim "vnode_release(cur)",   -- 1393
      .jmp 1395,   -- 1394
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1395
      .assign "cur" (.var "root"),   -- 1396
      .jmp 1398,   -- 1397
      .jmp 1409,   -- 1398
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1399
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1400
      .br (.ne (.var "sn") (.var "ov")) 1405,   -- 1401
      .assign "ov" (.var "sn"),   -- 1402
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1403
      .jmp 1401,   -- 1404
      .br (.eq (.var "ov") (.lit 1)) 1408,   -- 1405
      .prim "vnode_release(cur)",   -- 1406
      .jmp 1408,   -- 1407
      .assign "cur" (.var "w"),   -- 1408
      .jmp 1196,   -- 1409
      .br .tt 1431,   -- 1410
      .choose "lnk" (.lit 4),   -- 1411
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1412
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 1417,   -- 1413
      .choose "lnk" (.lit 4),   -- 1414
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1415
      .jmp 1413,   -- 1416
      .assign "stk" (.var "sq"),   -- 1417
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 1421,   -- 1418
      .jmp 1431,   -- 1419
      .jmp 1421,   -- 1420
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 1421
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1422
      .br (.ne (.var "sn") (.var "ov")) 1427,   -- 1423
      .assign "ov" (.var "sn"),   -- 1424
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1425
      .jmp 1423,   -- 1426
      .br (.eq (.var "ov") (.lit 1)) 1430,   -- 1427
      .prim "vnode_release(lnk)",   -- 1428
      .jmp 1430,   -- 1429
      .jmp 1410,   -- 1430
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1431
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1432
      .br (.ne (.var "sn") (.var "ov")) 1437,   -- 1433
      .assign "ov" (.var "sn"),   -- 1434
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1435
      .jmp 1433,   -- 1436
      .br (.eq (.var "ov") (.lit 1)) 1440,   -- 1437
      .prim "vnode_release(root)",   -- 1438
      .jmp 1440,   -- 1439
      .jmp 1442,   -- 1440
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1441
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1442
      .assign "t_" (.lit 0),   -- 1443
      .br (.eq (.var "r") (.lit 0)) 1447,   -- 1444
      .assign "hv" (.var "w"),   -- 1445
      .jmp 1447,   -- 1446
      .assign "h_" (.lit 0),   -- 1447
      .assign "h_" (.lit 0),   -- 1448
      .assign "h_" (.lit 0),   -- 1449
      .jmp 1528,   -- 1450
      .assign "op" (.lit 7),   -- 1451
      .br (.eq (.var "hf") (.lit 0)) 1463,   -- 1452
      .choose "mf" (.lit 3),   -- 1453
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1454
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1455
      .br (.ne (.var "e") (.lit 0)) 1462,   -- 1456
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1457
      .br (.eq (.var "ok") (.var "e")) 1461,   -- 1458
      .assign "hf" (.var "mf"),   -- 1459
      .jmp 1461,   -- 1460
      .jmp 1462,   -- 1461
      .jmp 1463,   -- 1462
      .assign "h_" (.lit 0),   -- 1463
      .assign "h_" (.lit 0),   -- 1464
      .assign "h_" (.lit 0),   -- 1465
      .assign "op" (.lit 6),   -- 1466
      .br (.ne (.var "hf") (.lit 0)) 1472,   -- 1467
      .assign "f" (.var "hf"),   -- 1468
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1469
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1470
      .jmp 1472,   -- 1471
      .assign "h_" (.lit 0),   -- 1472
      .assign "h_" (.lit 0),   -- 1473
      .assign "h_" (.lit 0),   -- 1474
      .assign "cf" (.var "hf"),   -- 1475
      .br (.eq (.var "cf") (.sym "NULL" 0)) 1479,   -- 1476
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1477
      .jmp 1528,   -- 1478
      .assign "op" (.lit 9),   -- 1479
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 1488,   -- 1480
      .assign "f" (.var "hf"),   -- 1481
      .load "x" (Ref.at "fv" (.var "f")),   -- 1482
      .br (.ne (.var "x") (.sym "NULL" 0)) 1486,   -- 1483
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1484
      .jmp 1486,   -- 1485
      .assign "hv" (.var "x"),   -- 1486
      .jmp 1488,   -- 1487
      .assign "h_" (.lit 0),   -- 1488
      .assign "h_" (.lit 0),   -- 1489
      .assign "h_" (.lit 0),   -- 1490
      .assign "cv" (.var "hv"),   -- 1491
      .br (.eq (.var "cv") (.sym "NULL" 0)) 1495,   -- 1492
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 1493
      .jmp 1497,   -- 1494
      .assign "cr" (.lit 0),   -- 1495
      .assign "g_" (.lit 0),   -- 1496
      .assign "op" (.lit 8),   -- 1497
      .br (.ne (.var "hf") (.lit 0)) 1525,   -- 1498
      .assign "f" (.var "hf"),   -- 1499
      .assign "hf" (.lit 0),   -- 1500
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 1501
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1502
      .br (.ne (.var "sn") (.var "ov")) 1507,   -- 1503
      .assign "ov" (.var "sn"),   -- 1504
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1505
      .jmp 1503,   -- 1506
      .br (.ne (.var "ov") (.lit 1)) 1510,   -- 1507
      .jmp 1524,   -- 1508
      .jmp 1510,   -- 1509
      .prim "file_release(f)",   -- 1510
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 1511
      .br (.ne (.var "x") (.sym "NULL" 0)) 1523,   -- 1512
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 1513
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1514
      .br (.ne (.var "sn") (.var "ov")) 1519,   -- 1515
      .assign "ov" (.var "sn"),   -- 1516
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1517
      .jmp 1515,   -- 1518
      .br (.eq (.var "ov") (.lit 1)) 1522,   -- 1519
      .prim "vnode_release(x)",   -- 1520
      .jmp 1522,   -- 1521
      .jmp 1523,   -- 1522
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 1523
      .jmp 1525,   -- 1524
      .assign "h_" (.lit 0),   -- 1525
      .assign "h_" (.lit 0),   -- 1526
      .assign "h_" (.lit 0),   -- 1527
      .jmp 2248,   -- 1528
      .choose "b" (.lit 2),   -- 1529
      .br (.ne (.var "b") (.lit 0)) 1832,   -- 1530
      .assign "op" (.lit 13),   -- 1531
      .assign "ls" (.var "hv"),   -- 1532
      .assign "lk" (.lit 0),   -- 1533
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 1549,   -- 1534
      .choose "root" (.lit 4),   -- 1535
      .br (.ne (.var "root") (.lit 0)) 1539,   -- 1536
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1537
      .jmp 1539,   -- 1538
      .br (.ne (.var "root") (.sym "NULL" 0)) 1548,   -- 1539
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1544,   -- 1540
      .assign "start" (.var "ls"),   -- 1541
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1542
      .jmp 1547,   -- 1543
      .choose "start" (.lit 3),   -- 1544
      .assign "start" (.add (.var "start") (.lit 1)),   -- 1545
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1546
      .jmp 1548,   -- 1547
      .jmp 1559,   -- 1548
      .choose "m" (.lit 3),   -- 1549
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1550
      .br (.ne (.var "x") (.sym "NULL" 0)) 1554,   -- 1551
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1552
      .jmp 1554,   -- 1553
      .assign "root" (.var "x"),   -- 1554
      .br (.ne (.var "root") (.sym "NULL" 0)) 1559,   -- 1555
      .assign "start" (.var "root"),   -- 1556
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1557
      .jmp 1559,   -- 1558
      .br (.ne (.var "root") (.sym "NULL" 0)) 1822,   -- 1559
      .assign "stk" (.lit 0),   -- 1560
      .assign "cur" (.var "start"),   -- 1561
      .assign "nl" (.lit 0),   -- 1562
      .choose "wk" (.lit 2),   -- 1563
      .br (.ne (.var "wk") (.lit 0)) 1577,   -- 1564
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1565
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1566
      .br (.ne (.var "sn") (.var "ov")) 1571,   -- 1567
      .assign "ov" (.var "sn"),   -- 1568
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1569
      .jmp 1567,   -- 1570
      .br (.eq (.var "ov") (.lit 1)) 1574,   -- 1571
      .prim "vnode_release(cur)",   -- 1572
      .jmp 1574,   -- 1573
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1574
      .assign "cur" (.var "root"),   -- 1575
      .jmp 1577,   -- 1576
      .br .tt 1791,   -- 1577
      .choose "wk" (.lit 5),   -- 1578
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 1616,   -- 1579
      .choose "lnk" (.lit 4),   -- 1580
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1581
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 1586,   -- 1582
      .choose "lnk" (.lit 4),   -- 1583
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1584
      .jmp 1582,   -- 1585
      .assign "stk" (.var "sq"),   -- 1586
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 1606,   -- 1587
      .choose "nd" (.lit 2),   -- 1588
      .br (.ne (.var "nd") (.lit 0)) 1602,   -- 1589
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1590
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1591
      .br (.ne (.var "sn") (.var "ov")) 1596,   -- 1592
      .assign "ov" (.var "sn"),   -- 1593
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1594
      .jmp 1592,   -- 1595
      .br (.eq (.var "ov") (.lit 1)) 1599,   -- 1596
      .prim "vnode_release(cur)",   -- 1597
      .jmp 1599,   -- 1598
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1599
      .jmp 1791,   -- 1600
      .jmp 1605,   -- 1601
      .assign "w" (.var "cur"),   -- 1602
      .assign "r" (.lit 0),   -- 1603
      .jmp 1791,   -- 1604
      .jmp 1615,   -- 1605
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 1606
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1607
      .br (.ne (.var "sn") (.var "ov")) 1612,   -- 1608
      .assign "ov" (.var "sn"),   -- 1609
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1610
      .jmp 1608,   -- 1611
      .br (.eq (.var "ov") (.lit 1)) 1615,   -- 1612
      .prim "vnode_release(lnk)",   -- 1613
      .jmp 1615,   -- 1614
      .jmp 1790,   -- 1615
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 1629,   -- 1616
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1617
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1618
      .br (.ne (.var "sn") (.var "ov")) 1623,   -- 1619
      .assign "ov" (.var "sn"),   -- 1620
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1621
      .jmp 1619,   -- 1622
      .br (.eq (.var "ov") (.lit 1)) 1626,   -- 1623
      .prim "vnode_release(cur)",   -- 1624
      .jmp 1626,   -- 1625
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 1626
      .jmp 1791,   -- 1627
      .jmp 1629,   -- 1628
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 1642,   -- 1629
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1630
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1631
      .br (.ne (.var "sn") (.var "ov")) 1636,   -- 1632
      .assign "ov" (.var "sn"),   -- 1633
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1634
      .jmp 1632,   -- 1635
      .br (.eq (.var "ov") (.lit 1)) 1639,   -- 1636
      .prim "vnode_release(cur)",   -- 1637
      .jmp 1639,   -- 1638
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1639
      .jmp 1791,   -- 1640
      .jmp 1642,   -- 1641
      .assign "dir" (.var "cur"),   -- 1642
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 1643
      .choose "sk" (.lit 4),   -- 1644
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 1658,   -- 1645
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1646
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1647
      .br (.ne (.var "sn") (.var "ov")) 1652,   -- 1648
      .assign "ov" (.var "sn"),   -- 1649
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1650
      .jmp 1648,   -- 1651
      .br (.eq (.var "ov") (.lit 1)) 1655,   -- 1652
      .prim "vnode_release(dir)",   -- 1653
      .jmp 1655,   -- 1654
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1655
      .jmp 1725,   -- 1656
      .jmp 1658,   -- 1657
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 1663,   -- 1658
      .assign "w" (.var "dir"),   -- 1659
      .assign "r" (.lit 0),   -- 1660
      .jmp 1725,   -- 1661
      .jmp 1663,   -- 1662
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 1687,   -- 1663
      .choose "m" (.lit 3),   -- 1664
      .br (.ne (.var "m") (.sym "NULL" 0)) 1686,   -- 1665
      .load "x" (Ref.at "mcov" (.var "m")),   -- 1666
      .br (.ne (.var "x") (.sym "NULL" 0)) 1670,   -- 1667
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1668
      .jmp 1670,   -- 1669
      .assign "c" (.var "x"),   -- 1670
      .br (.ne (.var "c") (.sym "NULL" 0)) 1684,   -- 1671
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1672
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1673
      .br (.ne (.var "sn") (.var "ov")) 1678,   -- 1674
      .assign "ov" (.var "sn"),   -- 1675
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1676
      .jmp 1674,   -- 1677
      .br (.eq (.var "ov") (.lit 1)) 1681,   -- 1678
      .prim "vnode_release(dir)",   -- 1679
      .jmp 1681,   -- 1680
      .assign "dir" (.var "c"),   -- 1681
      .choose "m" (.lit 3),   -- 1682
      .jmp 1685,   -- 1683
      .assign "m" (.sym "NULL" 0),   -- 1684
      .jmp 1665,   -- 1685
      .jmp 1687,   -- 1686
      .choose "w" (.lit 4),   -- 1687
      .br (.ne (.var "w") (.lit 0)) 1692,   -- 1688
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 1689
      .assign "r" (.lit 0),   -- 1690
      .jmp 1693,   -- 1691
      .assign "r" (.lit 1),   -- 1692
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1693
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1694
      .br (.ne (.var "sn") (.var "ov")) 1699,   -- 1695
      .assign "ov" (.var "sn"),   -- 1696
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1697
      .jmp 1695,   -- 1698
      .br (.eq (.var "ov") (.lit 1)) 1702,   -- 1699
      .prim "vnode_release(dir)",   -- 1700
      .jmp 1702,   -- 1701
      .br (.ne (.var "r") (.lit 0)) 1705,   -- 1702
      .jmp 1725,   -- 1703
      .jmp 1705,   -- 1704
      .choose "m" (.lit 3),   -- 1705
      .br (.ne (.var "m") (.sym "NULL" 0)) 1725,   -- 1706
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1707
      .br (.ne (.var "x") (.sym "NULL" 0)) 1711,   -- 1708
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1709
      .jmp 1711,   -- 1710
      .assign "c" (.var "x"),   -- 1711
      .br (.ne (.var "c") (.sym "NULL" 0)) 1724,   -- 1712
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1713
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1714
      .br (.ne (.var "sn") (.var "ov")) 1719,   -- 1715
      .assign "ov" (.var "sn"),   -- 1716
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1717
      .jmp 1715,   -- 1718
      .br (.eq (.var "ov") (.lit 1)) 1722,   -- 1719
      .prim "vnode_release(w)",   -- 1720
      .jmp 1722,   -- 1721
      .assign "w" (.var "c"),   -- 1722
      .jmp 1724,   -- 1723
      .jmp 1725,   -- 1724
      .br (.ne (.var "r") (.lit 0)) 1737,   -- 1725
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1726
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1727
      .br (.ne (.var "sn") (.var "ov")) 1732,   -- 1728
      .assign "ov" (.var "sn"),   -- 1729
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1730
      .jmp 1728,   -- 1731
      .br (.eq (.var "ov") (.lit 1)) 1735,   -- 1732
      .prim "vnode_release(cur)",   -- 1733
      .jmp 1735,   -- 1734
      .jmp 1791,   -- 1735
      .jmp 1737,   -- 1736
      .choose "fol" (.lit 2),   -- 1737
      .br (.ne (.var "fol") (.lit 0)) 1780,   -- 1738
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 1739
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 1762,   -- 1740
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1741
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1742
      .br (.ne (.var "sn") (.var "ov")) 1747,   -- 1743
      .assign "ov" (.var "sn"),   -- 1744
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1745
      .jmp 1743,   -- 1746
      .br (.eq (.var "ov") (.lit 1)) 1750,   -- 1747
      .prim "vnode_release(w)",   -- 1748
      .jmp 1750,   -- 1749
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1750
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1751
      .br (.ne (.var "sn") (.var "ov")) 1756,   -- 1752
      .assign "ov" (.var "sn"),   -- 1753
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1754
      .jmp 1752,   -- 1755
      .br (.eq (.var "ov") (.lit 1)) 1759,   -- 1756
      .prim "vnode_release(cur)",   -- 1757
      .jmp 1759,   -- 1758
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 1759
      .jmp 1791,   -- 1760
      .jmp 1762,   -- 1761
      .br (.lt (.lit 3) (.var "w")) 1764,   -- 1762
      .jmp 1762,   -- 1763
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 1764
      .choose "wk" (.lit 2),   -- 1765
      .br (.ne (.var "wk") (.lit 0)) 1779,   -- 1766
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1767
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1768
      .br (.ne (.var "sn") (.var "ov")) 1773,   -- 1769
      .assign "ov" (.var "sn"),   -- 1770
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1771
      .jmp 1769,   -- 1772
      .br (.eq (.var "ov") (.lit 1)) 1776,   -- 1773
      .prim "vnode_release(cur)",   -- 1774
      .jmp 1776,   -- 1775
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1776
      .assign "cur" (.var "root"),   -- 1777
      .jmp 1779,   -- 1778
      .jmp 1790,   -- 1779
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1780
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1781
      .br (.ne (.var "sn") (.var "ov")) 1786,   -- 1782
      .assign "ov" (.var "sn"),   -- 1783
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1784
      .jmp 1782,   -- 1785
      .br (.eq (.var "ov") (.lit 1)) 1789,   -- 1786
      .prim "vnode_release(cur)",   -- 1787
      .jmp 1789,   -- 1788
      .assign "cur" (.var "w"),   -- 1789
      .jmp 1577,   -- 1790
      .br .tt 1812,   -- 1791
      .choose "lnk" (.lit 4),   -- 1792
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1793
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 1798,   -- 1794
      .choose "lnk" (.lit 4),   -- 1795
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1796
      .jmp 1794,   -- 1797
      .assign "stk" (.var "sq"),   -- 1798
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 1802,   -- 1799
      .jmp 1812,   -- 1800
      .jmp 1802,   -- 1801
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 1802
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1803
      .br (.ne (.var "sn") (.var "ov")) 1808,   -- 1804
      .assign "ov" (.var "sn"),   -- 1805
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1806
      .jmp 1804,   -- 1807
      .br (.eq (.var "ov") (.lit 1)) 1811,   -- 1808
      .prim "vnode_release(lnk)",   -- 1809
      .jmp 1811,   -- 1810
      .jmp 1791,   -- 1811
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1812
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1813
      .br (.ne (.var "sn") (.var "ov")) 1818,   -- 1814
      .assign "ov" (.var "sn"),   -- 1815
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1816
      .jmp 1814,   -- 1817
      .br (.eq (.var "ov") (.lit 1)) 1821,   -- 1818
      .prim "vnode_release(root)",   -- 1819
      .jmp 1821,   -- 1820
      .jmp 1823,   -- 1821
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1822
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1823
      .assign "t_" (.lit 0),   -- 1824
      .br (.eq (.var "r") (.lit 0)) 1828,   -- 1825
      .assign "hv" (.var "w"),   -- 1826
      .jmp 1828,   -- 1827
      .assign "h_" (.lit 0),   -- 1828
      .assign "h_" (.lit 0),   -- 1829
      .assign "h_" (.lit 0),   -- 1830
      .jmp 2248,   -- 1831
      .assign "g_" (.lit 0),   -- 1832
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1836,   -- 1833
      .assign "cr" (.lit 0),   -- 1834
      .jmp 1934,   -- 1835
      .assign "op" (.lit 7),   -- 1836
      .br (.eq (.var "hf") (.lit 0)) 1848,   -- 1837
      .choose "mf" (.lit 3),   -- 1838
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1839
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1840
      .br (.ne (.var "e") (.lit 0)) 1847,   -- 1841
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1842
      .br (.eq (.var "ok") (.var "e")) 1846,   -- 1843
      .assign "hf" (.var "mf"),   -- 1844
      .jmp 1846,   -- 1845
      .jmp 1847,   -- 1846
      .jmp 1848,   -- 1847
      .assign "h_" (.lit 0),   -- 1848
      .assign "h_" (.lit 0),   -- 1849
      .assign "h_" (.lit 0),   -- 1850
      .assign "op" (.lit 6),   -- 1851
      .br (.ne (.var "hf") (.lit 0)) 1857,   -- 1852
      .assign "f" (.var "hf"),   -- 1853
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1854
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1855
      .jmp 1857,   -- 1856
      .assign "h_" (.lit 0),   -- 1857
      .assign "h_" (.lit 0),   -- 1858
      .assign "h_" (.lit 0),   -- 1859
      .assign "cf" (.var "hf"),   -- 1860
      .br (.eq (.var "cf") (.sym "NULL" 0)) 1864,   -- 1861
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1862
      .jmp 1934,   -- 1863
      .assign "cr" (.lit 0),   -- 1864
      .assign "op" (.lit 9),   -- 1865
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 1874,   -- 1866
      .assign "f" (.var "hf"),   -- 1867
      .load "x" (Ref.at "fv" (.var "f")),   -- 1868
      .br (.ne (.var "x") (.sym "NULL" 0)) 1872,   -- 1869
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1870
      .jmp 1872,   -- 1871
      .assign "hv" (.var "x"),   -- 1872
      .jmp 1874,   -- 1873
      .assign "h_" (.lit 0),   -- 1874
      .assign "h_" (.lit 0),   -- 1875
      .assign "h_" (.lit 0),   -- 1876
      .assign "cv" (.var "hv"),   -- 1877
      .br (.eq (.var "cv") (.sym "NULL" 0)) 1881,   -- 1878
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 1879
      .jmp 1903,   -- 1880
      .choose "d" (.lit 2),   -- 1881
      .br (.eq (.var "d") (.lit 0)) 1902,   -- 1882
      .assign "op" (.lit 3),   -- 1883
      .br (.ne (.var "hv") (.lit 0)) 1897,   -- 1884
      .assign "v" (.var "hv"),   -- 1885
      .assign "hv" (.lit 0),   -- 1886
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1887
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1888
      .br (.ne (.var "sn") (.var "ov")) 1893,   -- 1889
      .assign "ov" (.var "sn"),   -- 1890
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1891
      .jmp 1889,   -- 1892
      .br (.eq (.var "ov") (.lit 1)) 1896,   -- 1893
      .prim "vnode_release(v)",   -- 1894
      .jmp 1896,   -- 1895
      .jmp 1897,   -- 1896
      .assign "h_" (.lit 0),   -- 1897
      .assign "h_" (.lit 0),   -- 1898
      .assign "h_" (.lit 0),   -- 1899
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 1900
      .jmp 1903,   -- 1901
      .assign "g_" (.lit 0),   -- 1902
      .assign "op" (.lit 8),   -- 1903
      .br (.ne (.var "hf") (.lit 0)) 1931,   -- 1904
      .assign "f" (.var "hf"),   -- 1905
      .assign "hf" (.lit 0),   -- 1906
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 1907
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1908
      .br (.ne (.var "sn") (.var "ov")) 1913,   -- 1909
      .assign "ov" (.var "sn"),   -- 1910
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1911
      .jmp 1909,   -- 1912
      .br (.ne (.var "ov") (.lit 1)) 1916,   -- 1913
      .jmp 1930,   -- 1914
      .jmp 1916,   -- 1915
      .prim "file_release(f)",   -- 1916
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 1917
      .br (.ne (.var "x") (.sym "NULL" 0)) 1929,   -- 1918
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 1919
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1920
      .br (.ne (.var "sn") (.var "ov")) 1925,   -- 1921
      .assign "ov" (.var "sn"),   -- 1922
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1923
      .jmp 1921,   -- 1924
      .br (.eq (.var "ov") (.lit 1)) 1928,   -- 1925
      .prim "vnode_release(x)",   -- 1926
      .jmp 1928,   -- 1927
      .jmp 1929,   -- 1928
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 1929
      .jmp 1931,   -- 1930
      .assign "h_" (.lit 0),   -- 1931
      .assign "h_" (.lit 0),   -- 1932
      .assign "h_" (.lit 0),   -- 1933
      .br (.eq (.var "cr") (.lit 0)) 2248,   -- 1934
      .assign "op" (.lit 13),   -- 1935
      .assign "ls" (.var "hv"),   -- 1936
      .assign "lk" (.lit 0),   -- 1937
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 1953,   -- 1938
      .choose "root" (.lit 4),   -- 1939
      .br (.ne (.var "root") (.lit 0)) 1943,   -- 1940
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1941
      .jmp 1943,   -- 1942
      .br (.ne (.var "root") (.sym "NULL" 0)) 1952,   -- 1943
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1948,   -- 1944
      .assign "start" (.var "ls"),   -- 1945
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1946
      .jmp 1951,   -- 1947
      .choose "start" (.lit 3),   -- 1948
      .assign "start" (.add (.var "start") (.lit 1)),   -- 1949
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1950
      .jmp 1952,   -- 1951
      .jmp 1963,   -- 1952
      .choose "m" (.lit 3),   -- 1953
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1954
      .br (.ne (.var "x") (.sym "NULL" 0)) 1958,   -- 1955
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1956
      .jmp 1958,   -- 1957
      .assign "root" (.var "x"),   -- 1958
      .br (.ne (.var "root") (.sym "NULL" 0)) 1963,   -- 1959
      .assign "start" (.var "root"),   -- 1960
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1961
      .jmp 1963,   -- 1962
      .br (.ne (.var "root") (.sym "NULL" 0)) 2226,   -- 1963
      .assign "stk" (.lit 0),   -- 1964
      .assign "cur" (.var "start"),   -- 1965
      .assign "nl" (.lit 0),   -- 1966
      .choose "wk" (.lit 2),   -- 1967
      .br (.ne (.var "wk") (.lit 0)) 1981,   -- 1968
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1969
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1970
      .br (.ne (.var "sn") (.var "ov")) 1975,   -- 1971
      .assign "ov" (.var "sn"),   -- 1972
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1973
      .jmp 1971,   -- 1974
      .br (.eq (.var "ov") (.lit 1)) 1978,   -- 1975
      .prim "vnode_release(cur)",   -- 1976
      .jmp 1978,   -- 1977
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1978
      .assign "cur" (.var "root"),   -- 1979
      .jmp 1981,   -- 1980
      .br .tt 2195,   -- 1981
      .choose "wk" (.lit 5),   -- 1982
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2020,   -- 1983
      .choose "lnk" (.lit 4),   -- 1984
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1985
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 1990,   -- 1986
      .choose "lnk" (.lit 4),   -- 1987
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 1988
      .jmp 1986,   -- 1989
      .assign "stk" (.var "sq"),   -- 1990
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 2010,   -- 1991
      .choose "nd" (.lit 2),   -- 1992
      .br (.ne (.var "nd") (.lit 0)) 2006,   -- 1993
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1994
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1995
      .br (.ne (.var "sn") (.var "ov")) 2000,   -- 1996
      .assign "ov" (.var "sn"),   -- 1997
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1998
      .jmp 1996,   -- 1999
      .br (.eq (.var "ov") (.lit 1)) 2003,   -- 2000
      .prim "vnode_release(cur)",   -- 2001
      .jmp 2003,   -- 2002
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2003
      .jmp 2195,   -- 2004
      .jmp 2009,   -- 2005
      .assign "w" (.var "cur"),   -- 2006
      .assign "r" (.lit 0),   -- 2007
      .jmp 2195,   -- 2008
      .jmp 2019,   -- 2009
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 2010
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2011
      .br (.ne (.var "sn") (.var "ov")) 2016,   -- 2012
      .assign "ov" (.var "sn"),   -- 2013
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2014
      .jmp 2012,   -- 2015
      .br (.eq (.var "ov") (.lit 1)) 2019,   -- 2016
      .prim "vnode_release(lnk)",   -- 2017
      .jmp 2019,   -- 2018
      .jmp 2194,   -- 2019
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2033,   -- 2020
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2021
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2022
      .br (.ne (.var "sn") (.var "ov")) 2027,   -- 2023
      .assign "ov" (.var "sn"),   -- 2024
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2025
      .jmp 2023,   -- 2026
      .br (.eq (.var "ov") (.lit 1)) 2030,   -- 2027
      .prim "vnode_release(cur)",   -- 2028
      .jmp 2030,   -- 2029
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2030
      .jmp 2195,   -- 2031
      .jmp 2033,   -- 2032
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2046,   -- 2033
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2034
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2035
      .br (.ne (.var "sn") (.var "ov")) 2040,   -- 2036
      .assign "ov" (.var "sn"),   -- 2037
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2038
      .jmp 2036,   -- 2039
      .br (.eq (.var "ov") (.lit 1)) 2043,   -- 2040
      .prim "vnode_release(cur)",   -- 2041
      .jmp 2043,   -- 2042
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2043
      .jmp 2195,   -- 2044
      .jmp 2046,   -- 2045
      .assign "dir" (.var "cur"),   -- 2046
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 2047
      .choose "sk" (.lit 4),   -- 2048
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2062,   -- 2049
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2050
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2051
      .br (.ne (.var "sn") (.var "ov")) 2056,   -- 2052
      .assign "ov" (.var "sn"),   -- 2053
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2054
      .jmp 2052,   -- 2055
      .br (.eq (.var "ov") (.lit 1)) 2059,   -- 2056
      .prim "vnode_release(dir)",   -- 2057
      .jmp 2059,   -- 2058
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2059
      .jmp 2129,   -- 2060
      .jmp 2062,   -- 2061
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2067,   -- 2062
      .assign "w" (.var "dir"),   -- 2063
      .assign "r" (.lit 0),   -- 2064
      .jmp 2129,   -- 2065
      .jmp 2067,   -- 2066
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2091,   -- 2067
      .choose "m" (.lit 3),   -- 2068
      .br (.ne (.var "m") (.sym "NULL" 0)) 2090,   -- 2069
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2070
      .br (.ne (.var "x") (.sym "NULL" 0)) 2074,   -- 2071
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2072
      .jmp 2074,   -- 2073
      .assign "c" (.var "x"),   -- 2074
      .br (.ne (.var "c") (.sym "NULL" 0)) 2088,   -- 2075
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2076
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2077
      .br (.ne (.var "sn") (.var "ov")) 2082,   -- 2078
      .assign "ov" (.var "sn"),   -- 2079
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2080
      .jmp 2078,   -- 2081
      .br (.eq (.var "ov") (.lit 1)) 2085,   -- 2082
      .prim "vnode_release(dir)",   -- 2083
      .jmp 2085,   -- 2084
      .assign "dir" (.var "c"),   -- 2085
      .choose "m" (.lit 3),   -- 2086
      .jmp 2089,   -- 2087
      .assign "m" (.sym "NULL" 0),   -- 2088
      .jmp 2069,   -- 2089
      .jmp 2091,   -- 2090
      .choose "w" (.lit 4),   -- 2091
      .br (.ne (.var "w") (.lit 0)) 2096,   -- 2092
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2093
      .assign "r" (.lit 0),   -- 2094
      .jmp 2097,   -- 2095
      .assign "r" (.lit 1),   -- 2096
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2097
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2098
      .br (.ne (.var "sn") (.var "ov")) 2103,   -- 2099
      .assign "ov" (.var "sn"),   -- 2100
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2101
      .jmp 2099,   -- 2102
      .br (.eq (.var "ov") (.lit 1)) 2106,   -- 2103
      .prim "vnode_release(dir)",   -- 2104
      .jmp 2106,   -- 2105
      .br (.ne (.var "r") (.lit 0)) 2109,   -- 2106
      .jmp 2129,   -- 2107
      .jmp 2109,   -- 2108
      .choose "m" (.lit 3),   -- 2109
      .br (.ne (.var "m") (.sym "NULL" 0)) 2129,   -- 2110
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2111
      .br (.ne (.var "x") (.sym "NULL" 0)) 2115,   -- 2112
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2113
      .jmp 2115,   -- 2114
      .assign "c" (.var "x"),   -- 2115
      .br (.ne (.var "c") (.sym "NULL" 0)) 2128,   -- 2116
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2117
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2118
      .br (.ne (.var "sn") (.var "ov")) 2123,   -- 2119
      .assign "ov" (.var "sn"),   -- 2120
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2121
      .jmp 2119,   -- 2122
      .br (.eq (.var "ov") (.lit 1)) 2126,   -- 2123
      .prim "vnode_release(w)",   -- 2124
      .jmp 2126,   -- 2125
      .assign "w" (.var "c"),   -- 2126
      .jmp 2128,   -- 2127
      .jmp 2129,   -- 2128
      .br (.ne (.var "r") (.lit 0)) 2141,   -- 2129
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2130
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2131
      .br (.ne (.var "sn") (.var "ov")) 2136,   -- 2132
      .assign "ov" (.var "sn"),   -- 2133
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2134
      .jmp 2132,   -- 2135
      .br (.eq (.var "ov") (.lit 1)) 2139,   -- 2136
      .prim "vnode_release(cur)",   -- 2137
      .jmp 2139,   -- 2138
      .jmp 2195,   -- 2139
      .jmp 2141,   -- 2140
      .choose "fol" (.lit 2),   -- 2141
      .br (.ne (.var "fol") (.lit 0)) 2184,   -- 2142
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 2143
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 2166,   -- 2144
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2145
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2146
      .br (.ne (.var "sn") (.var "ov")) 2151,   -- 2147
      .assign "ov" (.var "sn"),   -- 2148
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2149
      .jmp 2147,   -- 2150
      .br (.eq (.var "ov") (.lit 1)) 2154,   -- 2151
      .prim "vnode_release(w)",   -- 2152
      .jmp 2154,   -- 2153
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2154
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2155
      .br (.ne (.var "sn") (.var "ov")) 2160,   -- 2156
      .assign "ov" (.var "sn"),   -- 2157
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2158
      .jmp 2156,   -- 2159
      .br (.eq (.var "ov") (.lit 1)) 2163,   -- 2160
      .prim "vnode_release(cur)",   -- 2161
      .jmp 2163,   -- 2162
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 2163
      .jmp 2195,   -- 2164
      .jmp 2166,   -- 2165
      .br (.lt (.lit 3) (.var "w")) 2168,   -- 2166
      .jmp 2166,   -- 2167
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 2168
      .choose "wk" (.lit 2),   -- 2169
      .br (.ne (.var "wk") (.lit 0)) 2183,   -- 2170
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2171
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2172
      .br (.ne (.var "sn") (.var "ov")) 2177,   -- 2173
      .assign "ov" (.var "sn"),   -- 2174
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2175
      .jmp 2173,   -- 2176
      .br (.eq (.var "ov") (.lit 1)) 2180,   -- 2177
      .prim "vnode_release(cur)",   -- 2178
      .jmp 2180,   -- 2179
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2180
      .assign "cur" (.var "root"),   -- 2181
      .jmp 2183,   -- 2182
      .jmp 2194,   -- 2183
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2184
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2185
      .br (.ne (.var "sn") (.var "ov")) 2190,   -- 2186
      .assign "ov" (.var "sn"),   -- 2187
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2188
      .jmp 2186,   -- 2189
      .br (.eq (.var "ov") (.lit 1)) 2193,   -- 2190
      .prim "vnode_release(cur)",   -- 2191
      .jmp 2193,   -- 2192
      .assign "cur" (.var "w"),   -- 2193
      .jmp 1981,   -- 2194
      .br .tt 2216,   -- 2195
      .choose "lnk" (.lit 4),   -- 2196
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2197
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 2202,   -- 2198
      .choose "lnk" (.lit 4),   -- 2199
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2200
      .jmp 2198,   -- 2201
      .assign "stk" (.var "sq"),   -- 2202
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 2206,   -- 2203
      .jmp 2216,   -- 2204
      .jmp 2206,   -- 2205
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 2206
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2207
      .br (.ne (.var "sn") (.var "ov")) 2212,   -- 2208
      .assign "ov" (.var "sn"),   -- 2209
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2210
      .jmp 2208,   -- 2211
      .br (.eq (.var "ov") (.lit 1)) 2215,   -- 2212
      .prim "vnode_release(lnk)",   -- 2213
      .jmp 2215,   -- 2214
      .jmp 2195,   -- 2215
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 2216
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2217
      .br (.ne (.var "sn") (.var "ov")) 2222,   -- 2218
      .assign "ov" (.var "sn"),   -- 2219
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2220
      .jmp 2218,   -- 2221
      .br (.eq (.var "ov") (.lit 1)) 2225,   -- 2222
      .prim "vnode_release(root)",   -- 2223
      .jmp 2225,   -- 2224
      .jmp 2227,   -- 2225
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 2226
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 2227
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2241,   -- 2228
      .assign "v" (.var "hv"),   -- 2229
      .assign "hv" (.lit 0),   -- 2230
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2231
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2232
      .br (.ne (.var "sn") (.var "ov")) 2237,   -- 2233
      .assign "ov" (.var "sn"),   -- 2234
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2235
      .jmp 2233,   -- 2236
      .br (.eq (.var "ov") (.lit 1)) 2240,   -- 2237
      .prim "vnode_release(v)",   -- 2238
      .jmp 2240,   -- 2239
      .jmp 2241,   -- 2240
      .br (.eq (.var "r") (.lit 0)) 2244,   -- 2241
      .assign "hv" (.var "w"),   -- 2242
      .jmp 2244,   -- 2243
      .assign "h_" (.lit 0),   -- 2244
      .assign "h_" (.lit 0),   -- 2245
      .assign "h_" (.lit 0),   -- 2246
      .jmp 2248,   -- 2247
      .assign "cv" (.var "hv"),   -- 2248
      .br (.ne (.var "cv") (.sym "NULL" 0)) 2269,   -- 2249
      .choose "cr" (.lit 18446744073709551616),   -- 2250
      .assign "op" (.lit 3),   -- 2251
      .br (.ne (.var "hv") (.lit 0)) 2265,   -- 2252
      .assign "v" (.var "hv"),   -- 2253
      .assign "hv" (.lit 0),   -- 2254
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2255
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2256
      .br (.ne (.var "sn") (.var "ov")) 2261,   -- 2257
      .assign "ov" (.var "sn"),   -- 2258
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2259
      .jmp 2257,   -- 2260
      .br (.eq (.var "ov") (.lit 1)) 2264,   -- 2261
      .prim "vnode_release(v)",   -- 2262
      .jmp 2264,   -- 2263
      .jmp 2265,   -- 2264
      .assign "h_" (.lit 0),   -- 2265
      .assign "h_" (.lit 0),   -- 2266
      .assign "h_" (.lit 0),   -- 2267
      .jmp 2269,   -- 2268
      .jmp 5461,   -- 2269
      .br (.eq (.var "kind") (.lit 2)) 3500,   -- 2270
      .choose "ce" (.lit 2),   -- 2271
      .br (.ne (.var "ce") (.lit 0)) 2373,   -- 2272
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 2276,   -- 2273
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 2274
      .jmp 2372,   -- 2275
      .assign "op" (.lit 7),   -- 2276
      .br (.eq (.var "hf") (.lit 0)) 2288,   -- 2277
      .choose "mf" (.lit 3),   -- 2278
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 2279
      .load "e" (Ref.at "fext" (.var "mf")),   -- 2280
      .br (.ne (.var "e") (.lit 0)) 2287,   -- 2281
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 2282
      .br (.eq (.var "ok") (.var "e")) 2286,   -- 2283
      .assign "hf" (.var "mf"),   -- 2284
      .jmp 2286,   -- 2285
      .jmp 2287,   -- 2286
      .jmp 2288,   -- 2287
      .assign "h_" (.lit 0),   -- 2288
      .assign "h_" (.lit 0),   -- 2289
      .assign "h_" (.lit 0),   -- 2290
      .assign "op" (.lit 6),   -- 2291
      .br (.ne (.var "hf") (.lit 0)) 2297,   -- 2292
      .assign "f" (.var "hf"),   -- 2293
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 2294
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 2295
      .jmp 2297,   -- 2296
      .assign "h_" (.lit 0),   -- 2297
      .assign "h_" (.lit 0),   -- 2298
      .assign "h_" (.lit 0),   -- 2299
      .assign "cf" (.var "hf"),   -- 2300
      .br (.eq (.var "cf") (.sym "NULL" 0)) 2304,   -- 2301
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2302
      .jmp 2372,   -- 2303
      .assign "op" (.lit 9),   -- 2304
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 2313,   -- 2305
      .assign "f" (.var "hf"),   -- 2306
      .load "x" (Ref.at "fv" (.var "f")),   -- 2307
      .br (.ne (.var "x") (.sym "NULL" 0)) 2311,   -- 2308
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2309
      .jmp 2311,   -- 2310
      .assign "hv" (.var "x"),   -- 2311
      .jmp 2313,   -- 2312
      .assign "h_" (.lit 0),   -- 2313
      .assign "h_" (.lit 0),   -- 2314
      .assign "h_" (.lit 0),   -- 2315
      .assign "cv" (.var "hv"),   -- 2316
      .br (.eq (.var "cv") (.sym "NULL" 0)) 2320,   -- 2317
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 2318
      .jmp 2341,   -- 2319
      .choose "cr" (.lit 18446744073709551616),   -- 2320
      .br (.eq (.var "cr") (.sym "ERR(EINVAL)" 18446744073709551594)) 2324,   -- 2321
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 2322
      .jmp 2324,   -- 2323
      .assign "op" (.lit 3),   -- 2324
      .br (.ne (.var "hv") (.lit 0)) 2338,   -- 2325
      .assign "v" (.var "hv"),   -- 2326
      .assign "hv" (.lit 0),   -- 2327
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2328
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2329
      .br (.ne (.var "sn") (.var "ov")) 2334,   -- 2330
      .assign "ov" (.var "sn"),   -- 2331
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2332
      .jmp 2330,   -- 2333
      .br (.eq (.var "ov") (.lit 1)) 2337,   -- 2334
      .prim "vnode_release(v)",   -- 2335
      .jmp 2337,   -- 2336
      .jmp 2338,   -- 2337
      .assign "h_" (.lit 0),   -- 2338
      .assign "h_" (.lit 0),   -- 2339
      .assign "h_" (.lit 0),   -- 2340
      .assign "op" (.lit 8),   -- 2341
      .br (.ne (.var "hf") (.lit 0)) 2369,   -- 2342
      .assign "f" (.var "hf"),   -- 2343
      .assign "hf" (.lit 0),   -- 2344
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 2345
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2346
      .br (.ne (.var "sn") (.var "ov")) 2351,   -- 2347
      .assign "ov" (.var "sn"),   -- 2348
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2349
      .jmp 2347,   -- 2350
      .br (.ne (.var "ov") (.lit 1)) 2354,   -- 2351
      .jmp 2368,   -- 2352
      .jmp 2354,   -- 2353
      .prim "file_release(f)",   -- 2354
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 2355
      .br (.ne (.var "x") (.sym "NULL" 0)) 2367,   -- 2356
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2357
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2358
      .br (.ne (.var "sn") (.var "ov")) 2363,   -- 2359
      .assign "ov" (.var "sn"),   -- 2360
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2361
      .jmp 2359,   -- 2362
      .br (.eq (.var "ov") (.lit 1)) 2366,   -- 2363
      .prim "vnode_release(x)",   -- 2364
      .jmp 2366,   -- 2365
      .jmp 2367,   -- 2366
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 2367
      .jmp 2369,   -- 2368
      .assign "h_" (.lit 0),   -- 2369
      .assign "h_" (.lit 0),   -- 2370
      .assign "h_" (.lit 0),   -- 2371
      .jmp 3499,   -- 2372
      .choose "ce" (.lit 2),   -- 2373
      .br (.ne (.var "ce") (.lit 0)) 2759,   -- 2374
      .choose "a" (.lit 2),   -- 2375
      .br (.eq (.var "a") (.lit 0)) 2379,   -- 2376
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 2377
      .jmp 2758,   -- 2378
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 2681,   -- 2379
      .assign "op" (.lit 13),   -- 2380
      .assign "ls" (.var "hv"),   -- 2381
      .assign "lk" (.lit 0),   -- 2382
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2398,   -- 2383
      .choose "root" (.lit 4),   -- 2384
      .br (.ne (.var "root") (.lit 0)) 2388,   -- 2385
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2386
      .jmp 2388,   -- 2387
      .br (.ne (.var "root") (.sym "NULL" 0)) 2397,   -- 2388
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2393,   -- 2389
      .assign "start" (.var "ls"),   -- 2390
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2391
      .jmp 2396,   -- 2392
      .choose "start" (.lit 3),   -- 2393
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2394
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2395
      .jmp 2397,   -- 2396
      .jmp 2408,   -- 2397
      .choose "m" (.lit 3),   -- 2398
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2399
      .br (.ne (.var "x") (.sym "NULL" 0)) 2403,   -- 2400
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2401
      .jmp 2403,   -- 2402
      .assign "root" (.var "x"),   -- 2403
      .br (.ne (.var "root") (.sym "NULL" 0)) 2408,   -- 2404
      .assign "start" (.var "root"),   -- 2405
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2406
      .jmp 2408,   -- 2407
      .br (.ne (.var "root") (.sym "NULL" 0)) 2671,   -- 2408
      .assign "stk" (.lit 0),   -- 2409
      .assign "cur" (.var "start"),   -- 2410
      .assign "nl" (.lit 0),   -- 2411
      .choose "wk" (.lit 2),   -- 2412
      .br (.ne (.var "wk") (.lit 0)) 2426,   -- 2413
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2414
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2415
      .br (.ne (.var "sn") (.var "ov")) 2420,   -- 2416
      .assign "ov" (.var "sn"),   -- 2417
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2418
      .jmp 2416,   -- 2419
      .br (.eq (.var "ov") (.lit 1)) 2423,   -- 2420
      .prim "vnode_release(cur)",   -- 2421
      .jmp 2423,   -- 2422
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2423
      .assign "cur" (.var "root"),   -- 2424
      .jmp 2426,   -- 2425
      .br .tt 2640,   -- 2426
      .choose "wk" (.lit 5),   -- 2427
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2465,   -- 2428
      .choose "lnk" (.lit 4),   -- 2429
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2430
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 2435,   -- 2431
      .choose "lnk" (.lit 4),   -- 2432
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2433
      .jmp 2431,   -- 2434
      .assign "stk" (.var "sq"),   -- 2435
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 2455,   -- 2436
      .choose "nd" (.lit 2),   -- 2437
      .br (.ne (.var "nd") (.lit 0)) 2451,   -- 2438
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2439
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2440
      .br (.ne (.var "sn") (.var "ov")) 2445,   -- 2441
      .assign "ov" (.var "sn"),   -- 2442
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2443
      .jmp 2441,   -- 2444
      .br (.eq (.var "ov") (.lit 1)) 2448,   -- 2445
      .prim "vnode_release(cur)",   -- 2446
      .jmp 2448,   -- 2447
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2448
      .jmp 2640,   -- 2449
      .jmp 2454,   -- 2450
      .assign "w" (.var "cur"),   -- 2451
      .assign "r" (.lit 0),   -- 2452
      .jmp 2640,   -- 2453
      .jmp 2464,   -- 2454
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 2455
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2456
      .br (.ne (.var "sn") (.var "ov")) 2461,   -- 2457
      .assign "ov" (.var "sn"),   -- 2458
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2459
      .jmp 2457,   -- 2460
      .br (.eq (.var "ov") (.lit 1)) 2464,   -- 2461
      .prim "vnode_release(lnk)",   -- 2462
      .jmp 2464,   -- 2463
      .jmp 2639,   -- 2464
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2478,   -- 2465
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2466
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2467
      .br (.ne (.var "sn") (.var "ov")) 2472,   -- 2468
      .assign "ov" (.var "sn"),   -- 2469
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2470
      .jmp 2468,   -- 2471
      .br (.eq (.var "ov") (.lit 1)) 2475,   -- 2472
      .prim "vnode_release(cur)",   -- 2473
      .jmp 2475,   -- 2474
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2475
      .jmp 2640,   -- 2476
      .jmp 2478,   -- 2477
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2491,   -- 2478
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2479
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2480
      .br (.ne (.var "sn") (.var "ov")) 2485,   -- 2481
      .assign "ov" (.var "sn"),   -- 2482
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2483
      .jmp 2481,   -- 2484
      .br (.eq (.var "ov") (.lit 1)) 2488,   -- 2485
      .prim "vnode_release(cur)",   -- 2486
      .jmp 2488,   -- 2487
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2488
      .jmp 2640,   -- 2489
      .jmp 2491,   -- 2490
      .assign "dir" (.var "cur"),   -- 2491
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 2492
      .choose "sk" (.lit 4),   -- 2493
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2507,   -- 2494
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2495
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2496
      .br (.ne (.var "sn") (.var "ov")) 2501,   -- 2497
      .assign "ov" (.var "sn"),   -- 2498
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2499
      .jmp 2497,   -- 2500
      .br (.eq (.var "ov") (.lit 1)) 2504,   -- 2501
      .prim "vnode_release(dir)",   -- 2502
      .jmp 2504,   -- 2503
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2504
      .jmp 2574,   -- 2505
      .jmp 2507,   -- 2506
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2512,   -- 2507
      .assign "w" (.var "dir"),   -- 2508
      .assign "r" (.lit 0),   -- 2509
      .jmp 2574,   -- 2510
      .jmp 2512,   -- 2511
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2536,   -- 2512
      .choose "m" (.lit 3),   -- 2513
      .br (.ne (.var "m") (.sym "NULL" 0)) 2535,   -- 2514
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2515
      .br (.ne (.var "x") (.sym "NULL" 0)) 2519,   -- 2516
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2517
      .jmp 2519,   -- 2518
      .assign "c" (.var "x"),   -- 2519
      .br (.ne (.var "c") (.sym "NULL" 0)) 2533,   -- 2520
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2521
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2522
      .br (.ne (.var "sn") (.var "ov")) 2527,   -- 2523
      .assign "ov" (.var "sn"),   -- 2524
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2525
      .jmp 2523,   -- 2526
      .br (.eq (.var "ov") (.lit 1)) 2530,   -- 2527
      .prim "vnode_release(dir)",   -- 2528
      .jmp 2530,   -- 2529
      .assign "dir" (.var "c"),   -- 2530
      .choose "m" (.lit 3),   -- 2531
      .jmp 2534,   -- 2532
      .assign "m" (.sym "NULL" 0),   -- 2533
      .jmp 2514,   -- 2534
      .jmp 2536,   -- 2535
      .choose "w" (.lit 4),   -- 2536
      .br (.ne (.var "w") (.lit 0)) 2541,   -- 2537
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2538
      .assign "r" (.lit 0),   -- 2539
      .jmp 2542,   -- 2540
      .assign "r" (.lit 1),   -- 2541
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2542
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2543
      .br (.ne (.var "sn") (.var "ov")) 2548,   -- 2544
      .assign "ov" (.var "sn"),   -- 2545
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2546
      .jmp 2544,   -- 2547
      .br (.eq (.var "ov") (.lit 1)) 2551,   -- 2548
      .prim "vnode_release(dir)",   -- 2549
      .jmp 2551,   -- 2550
      .br (.ne (.var "r") (.lit 0)) 2554,   -- 2551
      .jmp 2574,   -- 2552
      .jmp 2554,   -- 2553
      .choose "m" (.lit 3),   -- 2554
      .br (.ne (.var "m") (.sym "NULL" 0)) 2574,   -- 2555
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2556
      .br (.ne (.var "x") (.sym "NULL" 0)) 2560,   -- 2557
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2558
      .jmp 2560,   -- 2559
      .assign "c" (.var "x"),   -- 2560
      .br (.ne (.var "c") (.sym "NULL" 0)) 2573,   -- 2561
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2562
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2563
      .br (.ne (.var "sn") (.var "ov")) 2568,   -- 2564
      .assign "ov" (.var "sn"),   -- 2565
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2566
      .jmp 2564,   -- 2567
      .br (.eq (.var "ov") (.lit 1)) 2571,   -- 2568
      .prim "vnode_release(w)",   -- 2569
      .jmp 2571,   -- 2570
      .assign "w" (.var "c"),   -- 2571
      .jmp 2573,   -- 2572
      .jmp 2574,   -- 2573
      .br (.ne (.var "r") (.lit 0)) 2586,   -- 2574
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2575
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2576
      .br (.ne (.var "sn") (.var "ov")) 2581,   -- 2577
      .assign "ov" (.var "sn"),   -- 2578
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2579
      .jmp 2577,   -- 2580
      .br (.eq (.var "ov") (.lit 1)) 2584,   -- 2581
      .prim "vnode_release(cur)",   -- 2582
      .jmp 2584,   -- 2583
      .jmp 2640,   -- 2584
      .jmp 2586,   -- 2585
      .choose "fol" (.lit 2),   -- 2586
      .br (.ne (.var "fol") (.lit 0)) 2629,   -- 2587
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 2588
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 2611,   -- 2589
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2590
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2591
      .br (.ne (.var "sn") (.var "ov")) 2596,   -- 2592
      .assign "ov" (.var "sn"),   -- 2593
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2594
      .jmp 2592,   -- 2595
      .br (.eq (.var "ov") (.lit 1)) 2599,   -- 2596
      .prim "vnode_release(w)",   -- 2597
      .jmp 2599,   -- 2598
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2599
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2600
      .br (.ne (.var "sn") (.var "ov")) 2605,   -- 2601
      .assign "ov" (.var "sn"),   -- 2602
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2603
      .jmp 2601,   -- 2604
      .br (.eq (.var "ov") (.lit 1)) 2608,   -- 2605
      .prim "vnode_release(cur)",   -- 2606
      .jmp 2608,   -- 2607
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 2608
      .jmp 2640,   -- 2609
      .jmp 2611,   -- 2610
      .br (.lt (.lit 3) (.var "w")) 2613,   -- 2611
      .jmp 2611,   -- 2612
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 2613
      .choose "wk" (.lit 2),   -- 2614
      .br (.ne (.var "wk") (.lit 0)) 2628,   -- 2615
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2616
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2617
      .br (.ne (.var "sn") (.var "ov")) 2622,   -- 2618
      .assign "ov" (.var "sn"),   -- 2619
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2620
      .jmp 2618,   -- 2621
      .br (.eq (.var "ov") (.lit 1)) 2625,   -- 2622
      .prim "vnode_release(cur)",   -- 2623
      .jmp 2625,   -- 2624
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2625
      .assign "cur" (.var "root"),   -- 2626
      .jmp 2628,   -- 2627
      .jmp 2639,   -- 2628
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2629
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2630
      .br (.ne (.var "sn") (.var "ov")) 2635,   -- 2631
      .assign "ov" (.var "sn"),   -- 2632
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2633
      .jmp 2631,   -- 2634
      .br (.eq (.var "ov") (.lit 1)) 2638,   -- 2635
      .prim "vnode_release(cur)",   -- 2636
      .jmp 2638,   -- 2637
      .assign "cur" (.var "w"),   -- 2638
      .jmp 2426,   -- 2639
      .br .tt 2661,   -- 2640
      .choose "lnk" (.lit 4),   -- 2641
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2642
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 2647,   -- 2643
      .choose "lnk" (.lit 4),   -- 2644
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2645
      .jmp 2643,   -- 2646
      .assign "stk" (.var "sq"),   -- 2647
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 2651,   -- 2648
      .jmp 2661,   -- 2649
      .jmp 2651,   -- 2650
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 2651
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2652
      .br (.ne (.var "sn") (.var "ov")) 2657,   -- 2653
      .assign "ov" (.var "sn"),   -- 2654
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2655
      .jmp 2653,   -- 2656
      .br (.eq (.var "ov") (.lit 1)) 2660,   -- 2657
      .prim "vnode_release(lnk)",   -- 2658
      .jmp 2660,   -- 2659
      .jmp 2640,   -- 2660
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 2661
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2662
      .br (.ne (.var "sn") (.var "ov")) 2667,   -- 2663
      .assign "ov" (.var "sn"),   -- 2664
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2665
      .jmp 2663,   -- 2666
      .br (.eq (.var "ov") (.lit 1)) 2670,   -- 2667
      .prim "vnode_release(root)",   -- 2668
      .jmp 2670,   -- 2669
      .jmp 2672,   -- 2670
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 2671
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 2672
      .assign "t_" (.lit 0),   -- 2673
      .br (.eq (.var "r") (.lit 0)) 2677,   -- 2674
      .assign "hv" (.var "w"),   -- 2675
      .jmp 2677,   -- 2676
      .assign "h_" (.lit 0),   -- 2677
      .assign "h_" (.lit 0),   -- 2678
      .assign "h_" (.lit 0),   -- 2679
      .jmp 2758,   -- 2680
      .assign "op" (.lit 7),   -- 2681
      .br (.eq (.var "hf") (.lit 0)) 2693,   -- 2682
      .choose "mf" (.lit 3),   -- 2683
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 2684
      .load "e" (Ref.at "fext" (.var "mf")),   -- 2685
      .br (.ne (.var "e") (.lit 0)) 2692,   -- 2686
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 2687
      .br (.eq (.var "ok") (.var "e")) 2691,   -- 2688
      .assign "hf" (.var "mf"),   -- 2689
      .jmp 2691,   -- 2690
      .jmp 2692,   -- 2691
      .jmp 2693,   -- 2692
      .assign "h_" (.lit 0),   -- 2693
      .assign "h_" (.lit 0),   -- 2694
      .assign "h_" (.lit 0),   -- 2695
      .assign "op" (.lit 6),   -- 2696
      .br (.ne (.var "hf") (.lit 0)) 2702,   -- 2697
      .assign "f" (.var "hf"),   -- 2698
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 2699
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 2700
      .jmp 2702,   -- 2701
      .assign "h_" (.lit 0),   -- 2702
      .assign "h_" (.lit 0),   -- 2703
      .assign "h_" (.lit 0),   -- 2704
      .assign "cf" (.var "hf"),   -- 2705
      .br (.eq (.var "cf") (.sym "NULL" 0)) 2709,   -- 2706
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2707
      .jmp 2758,   -- 2708
      .assign "op" (.lit 9),   -- 2709
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 2718,   -- 2710
      .assign "f" (.var "hf"),   -- 2711
      .load "x" (Ref.at "fv" (.var "f")),   -- 2712
      .br (.ne (.var "x") (.sym "NULL" 0)) 2716,   -- 2713
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2714
      .jmp 2716,   -- 2715
      .assign "hv" (.var "x"),   -- 2716
      .jmp 2718,   -- 2717
      .assign "h_" (.lit 0),   -- 2718
      .assign "h_" (.lit 0),   -- 2719
      .assign "h_" (.lit 0),   -- 2720
      .assign "cv" (.var "hv"),   -- 2721
      .br (.eq (.var "cv") (.sym "NULL" 0)) 2725,   -- 2722
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2723
      .jmp 2727,   -- 2724
      .assign "cr" (.lit 0),   -- 2725
      .assign "g_" (.lit 0),   -- 2726
      .assign "op" (.lit 8),   -- 2727
      .br (.ne (.var "hf") (.lit 0)) 2755,   -- 2728
      .assign "f" (.var "hf"),   -- 2729
      .assign "hf" (.lit 0),   -- 2730
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 2731
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2732
      .br (.ne (.var "sn") (.var "ov")) 2737,   -- 2733
      .assign "ov" (.var "sn"),   -- 2734
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2735
      .jmp 2733,   -- 2736
      .br (.ne (.var "ov") (.lit 1)) 2740,   -- 2737
      .jmp 2754,   -- 2738
      .jmp 2740,   -- 2739
      .prim "file_release(f)",   -- 2740
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 2741
      .br (.ne (.var "x") (.sym "NULL" 0)) 2753,   -- 2742
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2743
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2744
      .br (.ne (.var "sn") (.var "ov")) 2749,   -- 2745
      .assign "ov" (.var "sn"),   -- 2746
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2747
      .jmp 2745,   -- 2748
      .br (.eq (.var "ov") (.lit 1)) 2752,   -- 2749
      .prim "vnode_release(x)",   -- 2750
      .jmp 2752,   -- 2751
      .jmp 2753,   -- 2752
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 2753
      .jmp 2755,   -- 2754
      .assign "h_" (.lit 0),   -- 2755
      .assign "h_" (.lit 0),   -- 2756
      .assign "h_" (.lit 0),   -- 2757
      .jmp 3478,   -- 2758
      .choose "b" (.lit 2),   -- 2759
      .br (.ne (.var "b") (.lit 0)) 3062,   -- 2760
      .assign "op" (.lit 13),   -- 2761
      .assign "ls" (.var "hv"),   -- 2762
      .assign "lk" (.lit 0),   -- 2763
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2779,   -- 2764
      .choose "root" (.lit 4),   -- 2765
      .br (.ne (.var "root") (.lit 0)) 2769,   -- 2766
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2767
      .jmp 2769,   -- 2768
      .br (.ne (.var "root") (.sym "NULL" 0)) 2778,   -- 2769
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2774,   -- 2770
      .assign "start" (.var "ls"),   -- 2771
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2772
      .jmp 2777,   -- 2773
      .choose "start" (.lit 3),   -- 2774
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2775
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2776
      .jmp 2778,   -- 2777
      .jmp 2789,   -- 2778
      .choose "m" (.lit 3),   -- 2779
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2780
      .br (.ne (.var "x") (.sym "NULL" 0)) 2784,   -- 2781
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2782
      .jmp 2784,   -- 2783
      .assign "root" (.var "x"),   -- 2784
      .br (.ne (.var "root") (.sym "NULL" 0)) 2789,   -- 2785
      .assign "start" (.var "root"),   -- 2786
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2787
      .jmp 2789,   -- 2788
      .br (.ne (.var "root") (.sym "NULL" 0)) 3052,   -- 2789
      .assign "stk" (.lit 0),   -- 2790
      .assign "cur" (.var "start"),   -- 2791
      .assign "nl" (.lit 0),   -- 2792
      .choose "wk" (.lit 2),   -- 2793
      .br (.ne (.var "wk") (.lit 0)) 2807,   -- 2794
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2795
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2796
      .br (.ne (.var "sn") (.var "ov")) 2801,   -- 2797
      .assign "ov" (.var "sn"),   -- 2798
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2799
      .jmp 2797,   -- 2800
      .br (.eq (.var "ov") (.lit 1)) 2804,   -- 2801
      .prim "vnode_release(cur)",   -- 2802
      .jmp 2804,   -- 2803
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2804
      .assign "cur" (.var "root"),   -- 2805
      .jmp 2807,   -- 2806
      .br .tt 3021,   -- 2807
      .choose "wk" (.lit 5),   -- 2808
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2846,   -- 2809
      .choose "lnk" (.lit 4),   -- 2810
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2811
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 2816,   -- 2812
      .choose "lnk" (.lit 4),   -- 2813
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 2814
      .jmp 2812,   -- 2815
      .assign "stk" (.var "sq"),   -- 2816
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 2836,   -- 2817
      .choose "nd" (.lit 2),   -- 2818
      .br (.ne (.var "nd") (.lit 0)) 2832,   -- 2819
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2820
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2821
      .br (.ne (.var "sn") (.var "ov")) 2826,   -- 2822
      .assign "ov" (.var "sn"),   -- 2823
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2824
      .jmp 2822,   -- 2825
      .br (.eq (.var "ov") (.lit 1)) 2829,   -- 2826
      .prim "vnode_release(cur)",   -- 2827
      .jmp 2829,   -- 2828
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2829
      .jmp 3021,   -- 2830
      .jmp 2835,   -- 2831
      .assign "w" (.var "cur"),   -- 2832
      .assign "r" (.lit 0),   -- 2833
      .jmp 3021,   -- 2834
      .jmp 2845,   -- 2835
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 2836
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2837
      .br (.ne (.var "sn") (.var "ov")) 2842,   -- 2838
      .assign "ov" (.var "sn"),   -- 2839
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2840
      .jmp 2838,   -- 2841
      .br (.eq (.var "ov") (.lit 1)) 2845,   -- 2842
      .prim "vnode_release(lnk)",   -- 2843
      .jmp 2845,   -- 2844
      .jmp 3020,   -- 2845
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2859,   -- 2846
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2847
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2848
      .br (.ne (.var "sn") (.var "ov")) 2853,   -- 2849
      .assign "ov" (.var "sn"),   -- 2850
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2851
      .jmp 2849,   -- 2852
      .br (.eq (.var "ov") (.lit 1)) 2856,   -- 2853
      .prim "vnode_release(cur)",   -- 2854
      .jmp 2856,   -- 2855
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2856
      .jmp 3021,   -- 2857
      .jmp 2859,   -- 2858
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2872,   -- 2859
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2860
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2861
      .br (.ne (.var "sn") (.var "ov")) 2866,   -- 2862
      .assign "ov" (.var "sn"),   -- 2863
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2864
      .jmp 2862,   -- 2865
      .br (.eq (.var "ov") (.lit 1)) 2869,   -- 2866
      .prim "vnode_release(cur)",   -- 2867
      .jmp 2869,   -- 2868
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2869
      .jmp 3021,   -- 2870
      .jmp 2872,   -- 2871
      .assign "dir" (.var "cur"),   -- 2872
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 2873
      .choose "sk" (.lit 4),   -- 2874
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2888,   -- 2875
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2876
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2877
      .br (.ne (.var "sn") (.var "ov")) 2882,   -- 2878
      .assign "ov" (.var "sn"),   -- 2879
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2880
      .jmp 2878,   -- 2881
      .br (.eq (.var "ov") (.lit 1)) 2885,   -- 2882
      .prim "vnode_release(dir)",   -- 2883
      .jmp 2885,   -- 2884
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2885
      .jmp 2955,   -- 2886
      .jmp 2888,   -- 2887
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2893,   -- 2888
      .assign "w" (.var "dir"),   -- 2889
      .assign "r" (.lit 0),   -- 2890
      .jmp 2955,   -- 2891
      .jmp 2893,   -- 2892
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2917,   -- 2893
      .choose "m" (.lit 3),   -- 2894
      .br (.ne (.var "m") (.sym "NULL" 0)) 2916,   -- 2895
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2896
      .br (.ne (.var "x") (.sym "NULL" 0)) 2900,   -- 2897
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2898
      .jmp 2900,   -- 2899
      .assign "c" (.var "x"),   -- 2900
      .br (.ne (.var "c") (.sym "NULL" 0)) 2914,   -- 2901
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2902
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2903
      .br (.ne (.var "sn") (.var "ov")) 2908,   -- 2904
      .assign "ov" (.var "sn"),   -- 2905
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2906
      .jmp 2904,   -- 2907
      .br (.eq (.var "ov") (.lit 1)) 2911,   -- 2908
      .prim "vnode_release(dir)",   -- 2909
      .jmp 2911,   -- 2910
      .assign "dir" (.var "c"),   -- 2911
      .choose "m" (.lit 3),   -- 2912
      .jmp 2915,   -- 2913
      .assign "m" (.sym "NULL" 0),   -- 2914
      .jmp 2895,   -- 2915
      .jmp 2917,   -- 2916
      .choose "w" (.lit 4),   -- 2917
      .br (.ne (.var "w") (.lit 0)) 2922,   -- 2918
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2919
      .assign "r" (.lit 0),   -- 2920
      .jmp 2923,   -- 2921
      .assign "r" (.lit 1),   -- 2922
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2923
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2924
      .br (.ne (.var "sn") (.var "ov")) 2929,   -- 2925
      .assign "ov" (.var "sn"),   -- 2926
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2927
      .jmp 2925,   -- 2928
      .br (.eq (.var "ov") (.lit 1)) 2932,   -- 2929
      .prim "vnode_release(dir)",   -- 2930
      .jmp 2932,   -- 2931
      .br (.ne (.var "r") (.lit 0)) 2935,   -- 2932
      .jmp 2955,   -- 2933
      .jmp 2935,   -- 2934
      .choose "m" (.lit 3),   -- 2935
      .br (.ne (.var "m") (.sym "NULL" 0)) 2955,   -- 2936
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2937
      .br (.ne (.var "x") (.sym "NULL" 0)) 2941,   -- 2938
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2939
      .jmp 2941,   -- 2940
      .assign "c" (.var "x"),   -- 2941
      .br (.ne (.var "c") (.sym "NULL" 0)) 2954,   -- 2942
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2943
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2944
      .br (.ne (.var "sn") (.var "ov")) 2949,   -- 2945
      .assign "ov" (.var "sn"),   -- 2946
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2947
      .jmp 2945,   -- 2948
      .br (.eq (.var "ov") (.lit 1)) 2952,   -- 2949
      .prim "vnode_release(w)",   -- 2950
      .jmp 2952,   -- 2951
      .assign "w" (.var "c"),   -- 2952
      .jmp 2954,   -- 2953
      .jmp 2955,   -- 2954
      .br (.ne (.var "r") (.lit 0)) 2967,   -- 2955
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2956
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2957
      .br (.ne (.var "sn") (.var "ov")) 2962,   -- 2958
      .assign "ov" (.var "sn"),   -- 2959
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2960
      .jmp 2958,   -- 2961
      .br (.eq (.var "ov") (.lit 1)) 2965,   -- 2962
      .prim "vnode_release(cur)",   -- 2963
      .jmp 2965,   -- 2964
      .jmp 3021,   -- 2965
      .jmp 2967,   -- 2966
      .choose "fol" (.lit 2),   -- 2967
      .br (.ne (.var "fol") (.lit 0)) 3010,   -- 2968
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 2969
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 2992,   -- 2970
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2971
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2972
      .br (.ne (.var "sn") (.var "ov")) 2977,   -- 2973
      .assign "ov" (.var "sn"),   -- 2974
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2975
      .jmp 2973,   -- 2976
      .br (.eq (.var "ov") (.lit 1)) 2980,   -- 2977
      .prim "vnode_release(w)",   -- 2978
      .jmp 2980,   -- 2979
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2980
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2981
      .br (.ne (.var "sn") (.var "ov")) 2986,   -- 2982
      .assign "ov" (.var "sn"),   -- 2983
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2984
      .jmp 2982,   -- 2985
      .br (.eq (.var "ov") (.lit 1)) 2989,   -- 2986
      .prim "vnode_release(cur)",   -- 2987
      .jmp 2989,   -- 2988
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 2989
      .jmp 3021,   -- 2990
      .jmp 2992,   -- 2991
      .br (.lt (.lit 3) (.var "w")) 2994,   -- 2992
      .jmp 2992,   -- 2993
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 2994
      .choose "wk" (.lit 2),   -- 2995
      .br (.ne (.var "wk") (.lit 0)) 3009,   -- 2996
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2997
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2998
      .br (.ne (.var "sn") (.var "ov")) 3003,   -- 2999
      .assign "ov" (.var "sn"),   -- 3000
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3001
      .jmp 2999,   -- 3002
      .br (.eq (.var "ov") (.lit 1)) 3006,   -- 3003
      .prim "vnode_release(cur)",   -- 3004
      .jmp 3006,   -- 3005
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3006
      .assign "cur" (.var "root"),   -- 3007
      .jmp 3009,   -- 3008
      .jmp 3020,   -- 3009
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3010
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3011
      .br (.ne (.var "sn") (.var "ov")) 3016,   -- 3012
      .assign "ov" (.var "sn"),   -- 3013
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3014
      .jmp 3012,   -- 3015
      .br (.eq (.var "ov") (.lit 1)) 3019,   -- 3016
      .prim "vnode_release(cur)",   -- 3017
      .jmp 3019,   -- 3018
      .assign "cur" (.var "w"),   -- 3019
      .jmp 2807,   -- 3020
      .br .tt 3042,   -- 3021
      .choose "lnk" (.lit 4),   -- 3022
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3023
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 3028,   -- 3024
      .choose "lnk" (.lit 4),   -- 3025
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3026
      .jmp 3024,   -- 3027
      .assign "stk" (.var "sq"),   -- 3028
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 3032,   -- 3029
      .jmp 3042,   -- 3030
      .jmp 3032,   -- 3031
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 3032
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3033
      .br (.ne (.var "sn") (.var "ov")) 3038,   -- 3034
      .assign "ov" (.var "sn"),   -- 3035
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3036
      .jmp 3034,   -- 3037
      .br (.eq (.var "ov") (.lit 1)) 3041,   -- 3038
      .prim "vnode_release(lnk)",   -- 3039
      .jmp 3041,   -- 3040
      .jmp 3021,   -- 3041
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3042
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3043
      .br (.ne (.var "sn") (.var "ov")) 3048,   -- 3044
      .assign "ov" (.var "sn"),   -- 3045
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3046
      .jmp 3044,   -- 3047
      .br (.eq (.var "ov") (.lit 1)) 3051,   -- 3048
      .prim "vnode_release(root)",   -- 3049
      .jmp 3051,   -- 3050
      .jmp 3053,   -- 3051
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3052
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 3053
      .assign "t_" (.lit 0),   -- 3054
      .br (.eq (.var "r") (.lit 0)) 3058,   -- 3055
      .assign "hv" (.var "w"),   -- 3056
      .jmp 3058,   -- 3057
      .assign "h_" (.lit 0),   -- 3058
      .assign "h_" (.lit 0),   -- 3059
      .assign "h_" (.lit 0),   -- 3060
      .jmp 3478,   -- 3061
      .assign "g_" (.lit 0),   -- 3062
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 3066,   -- 3063
      .assign "cr" (.lit 0),   -- 3064
      .jmp 3164,   -- 3065
      .assign "op" (.lit 7),   -- 3066
      .br (.eq (.var "hf") (.lit 0)) 3078,   -- 3067
      .choose "mf" (.lit 3),   -- 3068
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 3069
      .load "e" (Ref.at "fext" (.var "mf")),   -- 3070
      .br (.ne (.var "e") (.lit 0)) 3077,   -- 3071
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 3072
      .br (.eq (.var "ok") (.var "e")) 3076,   -- 3073
      .assign "hf" (.var "mf"),   -- 3074
      .jmp 3076,   -- 3075
      .jmp 3077,   -- 3076
      .jmp 3078,   -- 3077
      .assign "h_" (.lit 0),   -- 3078
      .assign "h_" (.lit 0),   -- 3079
      .assign "h_" (.lit 0),   -- 3080
      .assign "op" (.lit 6),   -- 3081
      .br (.ne (.var "hf") (.lit 0)) 3087,   -- 3082
      .assign "f" (.var "hf"),   -- 3083
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 3084
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 3085
      .jmp 3087,   -- 3086
      .assign "h_" (.lit 0),   -- 3087
      .assign "h_" (.lit 0),   -- 3088
      .assign "h_" (.lit 0),   -- 3089
      .assign "cf" (.var "hf"),   -- 3090
      .br (.eq (.var "cf") (.sym "NULL" 0)) 3094,   -- 3091
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3092
      .jmp 3164,   -- 3093
      .assign "cr" (.lit 0),   -- 3094
      .assign "op" (.lit 9),   -- 3095
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 3104,   -- 3096
      .assign "f" (.var "hf"),   -- 3097
      .load "x" (Ref.at "fv" (.var "f")),   -- 3098
      .br (.ne (.var "x") (.sym "NULL" 0)) 3102,   -- 3099
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3100
      .jmp 3102,   -- 3101
      .assign "hv" (.var "x"),   -- 3102
      .jmp 3104,   -- 3103
      .assign "h_" (.lit 0),   -- 3104
      .assign "h_" (.lit 0),   -- 3105
      .assign "h_" (.lit 0),   -- 3106
      .assign "cv" (.var "hv"),   -- 3107
      .br (.eq (.var "cv") (.sym "NULL" 0)) 3111,   -- 3108
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3109
      .jmp 3133,   -- 3110
      .choose "d" (.lit 2),   -- 3111
      .br (.eq (.var "d") (.lit 0)) 3132,   -- 3112
      .assign "op" (.lit 3),   -- 3113
      .br (.ne (.var "hv") (.lit 0)) 3127,   -- 3114
      .assign "v" (.var "hv"),   -- 3115
      .assign "hv" (.lit 0),   -- 3116
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3117
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3118
      .br (.ne (.var "sn") (.var "ov")) 3123,   -- 3119
      .assign "ov" (.var "sn"),   -- 3120
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3121
      .jmp 3119,   -- 3122
      .br (.eq (.var "ov") (.lit 1)) 3126,   -- 3123
      .prim "vnode_release(v)",   -- 3124
      .jmp 3126,   -- 3125
      .jmp 3127,   -- 3126
      .assign "h_" (.lit 0),   -- 3127
      .assign "h_" (.lit 0),   -- 3128
      .assign "h_" (.lit 0),   -- 3129
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3130
      .jmp 3133,   -- 3131
      .assign "g_" (.lit 0),   -- 3132
      .assign "op" (.lit 8),   -- 3133
      .br (.ne (.var "hf") (.lit 0)) 3161,   -- 3134
      .assign "f" (.var "hf"),   -- 3135
      .assign "hf" (.lit 0),   -- 3136
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 3137
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3138
      .br (.ne (.var "sn") (.var "ov")) 3143,   -- 3139
      .assign "ov" (.var "sn"),   -- 3140
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3141
      .jmp 3139,   -- 3142
      .br (.ne (.var "ov") (.lit 1)) 3146,   -- 3143
      .jmp 3160,   -- 3144
      .jmp 3146,   -- 3145
      .prim "file_release(f)",   -- 3146
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 3147
      .br (.ne (.var "x") (.sym "NULL" 0)) 3159,   -- 3148
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 3149
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3150
      .br (.ne (.var "sn") (.var "ov")) 3155,   -- 3151
      .assign "ov" (.var "sn"),   -- 3152
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3153
      .jmp 3151,   -- 3154
      .br (.eq (.var "ov") (.lit 1)) 3158,   -- 3155
      .prim "vnode_release(x)",   -- 3156
      .jmp 3158,   -- 3157
      .jmp 3159,   -- 3158
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 3159
      .jmp 3161,   -- 3160
      .assign "h_" (.lit 0),   -- 3161
      .assign "h_" (.lit 0),   -- 3162
      .assign "h_" (.lit 0),   -- 3163
      .br (.eq (.var "cr") (.lit 0)) 3478,   -- 3164
      .assign "op" (.lit 13),   -- 3165
      .assign "ls" (.var "hv"),   -- 3166
      .assign "lk" (.lit 0),   -- 3167
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 3183,   -- 3168
      .choose "root" (.lit 4),   -- 3169
      .br (.ne (.var "root") (.lit 0)) 3173,   -- 3170
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3171
      .jmp 3173,   -- 3172
      .br (.ne (.var "root") (.sym "NULL" 0)) 3182,   -- 3173
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3178,   -- 3174
      .assign "start" (.var "ls"),   -- 3175
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3176
      .jmp 3181,   -- 3177
      .choose "start" (.lit 3),   -- 3178
      .assign "start" (.add (.var "start") (.lit 1)),   -- 3179
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3180
      .jmp 3182,   -- 3181
      .jmp 3193,   -- 3182
      .choose "m" (.lit 3),   -- 3183
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3184
      .br (.ne (.var "x") (.sym "NULL" 0)) 3188,   -- 3185
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3186
      .jmp 3188,   -- 3187
      .assign "root" (.var "x"),   -- 3188
      .br (.ne (.var "root") (.sym "NULL" 0)) 3193,   -- 3189
      .assign "start" (.var "root"),   -- 3190
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3191
      .jmp 3193,   -- 3192
      .br (.ne (.var "root") (.sym "NULL" 0)) 3456,   -- 3193
      .assign "stk" (.lit 0),   -- 3194
      .assign "cur" (.var "start"),   -- 3195
      .assign "nl" (.lit 0),   -- 3196
      .choose "wk" (.lit 2),   -- 3197
      .br (.ne (.var "wk") (.lit 0)) 3211,   -- 3198
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3199
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3200
      .br (.ne (.var "sn") (.var "ov")) 3205,   -- 3201
      .assign "ov" (.var "sn"),   -- 3202
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3203
      .jmp 3201,   -- 3204
      .br (.eq (.var "ov") (.lit 1)) 3208,   -- 3205
      .prim "vnode_release(cur)",   -- 3206
      .jmp 3208,   -- 3207
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3208
      .assign "cur" (.var "root"),   -- 3209
      .jmp 3211,   -- 3210
      .br .tt 3425,   -- 3211
      .choose "wk" (.lit 5),   -- 3212
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 3250,   -- 3213
      .choose "lnk" (.lit 4),   -- 3214
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3215
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 3220,   -- 3216
      .choose "lnk" (.lit 4),   -- 3217
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3218
      .jmp 3216,   -- 3219
      .assign "stk" (.var "sq"),   -- 3220
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 3240,   -- 3221
      .choose "nd" (.lit 2),   -- 3222
      .br (.ne (.var "nd") (.lit 0)) 3236,   -- 3223
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3224
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3225
      .br (.ne (.var "sn") (.var "ov")) 3230,   -- 3226
      .assign "ov" (.var "sn"),   -- 3227
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3228
      .jmp 3226,   -- 3229
      .br (.eq (.var "ov") (.lit 1)) 3233,   -- 3230
      .prim "vnode_release(cur)",   -- 3231
      .jmp 3233,   -- 3232
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3233
      .jmp 3425,   -- 3234
      .jmp 3239,   -- 3235
      .assign "w" (.var "cur"),   -- 3236
      .assign "r" (.lit 0),   -- 3237
      .jmp 3425,   -- 3238
      .jmp 3249,   -- 3239
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 3240
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3241
      .br (.ne (.var "sn") (.var "ov")) 3246,   -- 3242
      .assign "ov" (.var "sn"),   -- 3243
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3244
      .jmp 3242,   -- 3245
      .br (.eq (.var "ov") (.lit 1)) 3249,   -- 3246
      .prim "vnode_release(lnk)",   -- 3247
      .jmp 3249,   -- 3248
      .jmp 3424,   -- 3249
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 3263,   -- 3250
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3251
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3252
      .br (.ne (.var "sn") (.var "ov")) 3257,   -- 3253
      .assign "ov" (.var "sn"),   -- 3254
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3255
      .jmp 3253,   -- 3256
      .br (.eq (.var "ov") (.lit 1)) 3260,   -- 3257
      .prim "vnode_release(cur)",   -- 3258
      .jmp 3260,   -- 3259
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 3260
      .jmp 3425,   -- 3261
      .jmp 3263,   -- 3262
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 3276,   -- 3263
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3264
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3265
      .br (.ne (.var "sn") (.var "ov")) 3270,   -- 3266
      .assign "ov" (.var "sn"),   -- 3267
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3268
      .jmp 3266,   -- 3269
      .br (.eq (.var "ov") (.lit 1)) 3273,   -- 3270
      .prim "vnode_release(cur)",   -- 3271
      .jmp 3273,   -- 3272
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3273
      .jmp 3425,   -- 3274
      .jmp 3276,   -- 3275
      .assign "dir" (.var "cur"),   -- 3276
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 3277
      .choose "sk" (.lit 4),   -- 3278
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 3292,   -- 3279
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3280
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3281
      .br (.ne (.var "sn") (.var "ov")) 3286,   -- 3282
      .assign "ov" (.var "sn"),   -- 3283
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3284
      .jmp 3282,   -- 3285
      .br (.eq (.var "ov") (.lit 1)) 3289,   -- 3286
      .prim "vnode_release(dir)",   -- 3287
      .jmp 3289,   -- 3288
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3289
      .jmp 3359,   -- 3290
      .jmp 3292,   -- 3291
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 3297,   -- 3292
      .assign "w" (.var "dir"),   -- 3293
      .assign "r" (.lit 0),   -- 3294
      .jmp 3359,   -- 3295
      .jmp 3297,   -- 3296
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 3321,   -- 3297
      .choose "m" (.lit 3),   -- 3298
      .br (.ne (.var "m") (.sym "NULL" 0)) 3320,   -- 3299
      .load "x" (Ref.at "mcov" (.var "m")),   -- 3300
      .br (.ne (.var "x") (.sym "NULL" 0)) 3304,   -- 3301
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3302
      .jmp 3304,   -- 3303
      .assign "c" (.var "x"),   -- 3304
      .br (.ne (.var "c") (.sym "NULL" 0)) 3318,   -- 3305
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3306
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3307
      .br (.ne (.var "sn") (.var "ov")) 3312,   -- 3308
      .assign "ov" (.var "sn"),   -- 3309
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3310
      .jmp 3308,   -- 3311
      .br (.eq (.var "ov") (.lit 1)) 3315,   -- 3312
      .prim "vnode_release(dir)",   -- 3313
      .jmp 3315,   -- 3314
      .assign "dir" (.var "c"),   -- 3315
      .choose "m" (.lit 3),   -- 3316
      .jmp 3319,   -- 3317
      .assign "m" (.sym "NULL" 0),   -- 3318
      .jmp 3299,   -- 3319
      .jmp 3321,   -- 3320
      .choose "w" (.lit 4),   -- 3321
      .br (.ne (.var "w") (.lit 0)) 3326,   -- 3322
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 3323
      .assign "r" (.lit 0),   -- 3324
      .jmp 3327,   -- 3325
      .assign "r" (.lit 1),   -- 3326
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3327
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3328
      .br (.ne (.var "sn") (.var "ov")) 3333,   -- 3329
      .assign "ov" (.var "sn"),   -- 3330
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3331
      .jmp 3329,   -- 3332
      .br (.eq (.var "ov") (.lit 1)) 3336,   -- 3333
      .prim "vnode_release(dir)",   -- 3334
      .jmp 3336,   -- 3335
      .br (.ne (.var "r") (.lit 0)) 3339,   -- 3336
      .jmp 3359,   -- 3337
      .jmp 3339,   -- 3338
      .choose "m" (.lit 3),   -- 3339
      .br (.ne (.var "m") (.sym "NULL" 0)) 3359,   -- 3340
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3341
      .br (.ne (.var "x") (.sym "NULL" 0)) 3345,   -- 3342
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3343
      .jmp 3345,   -- 3344
      .assign "c" (.var "x"),   -- 3345
      .br (.ne (.var "c") (.sym "NULL" 0)) 3358,   -- 3346
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3347
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3348
      .br (.ne (.var "sn") (.var "ov")) 3353,   -- 3349
      .assign "ov" (.var "sn"),   -- 3350
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3351
      .jmp 3349,   -- 3352
      .br (.eq (.var "ov") (.lit 1)) 3356,   -- 3353
      .prim "vnode_release(w)",   -- 3354
      .jmp 3356,   -- 3355
      .assign "w" (.var "c"),   -- 3356
      .jmp 3358,   -- 3357
      .jmp 3359,   -- 3358
      .br (.ne (.var "r") (.lit 0)) 3371,   -- 3359
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3360
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3361
      .br (.ne (.var "sn") (.var "ov")) 3366,   -- 3362
      .assign "ov" (.var "sn"),   -- 3363
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3364
      .jmp 3362,   -- 3365
      .br (.eq (.var "ov") (.lit 1)) 3369,   -- 3366
      .prim "vnode_release(cur)",   -- 3367
      .jmp 3369,   -- 3368
      .jmp 3425,   -- 3369
      .jmp 3371,   -- 3370
      .choose "fol" (.lit 2),   -- 3371
      .br (.ne (.var "fol") (.lit 0)) 3414,   -- 3372
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 3373
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 3396,   -- 3374
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3375
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3376
      .br (.ne (.var "sn") (.var "ov")) 3381,   -- 3377
      .assign "ov" (.var "sn"),   -- 3378
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3379
      .jmp 3377,   -- 3380
      .br (.eq (.var "ov") (.lit 1)) 3384,   -- 3381
      .prim "vnode_release(w)",   -- 3382
      .jmp 3384,   -- 3383
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3384
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3385
      .br (.ne (.var "sn") (.var "ov")) 3390,   -- 3386
      .assign "ov" (.var "sn"),   -- 3387
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3388
      .jmp 3386,   -- 3389
      .br (.eq (.var "ov") (.lit 1)) 3393,   -- 3390
      .prim "vnode_release(cur)",   -- 3391
      .jmp 3393,   -- 3392
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 3393
      .jmp 3425,   -- 3394
      .jmp 3396,   -- 3395
      .br (.lt (.lit 3) (.var "w")) 3398,   -- 3396
      .jmp 3396,   -- 3397
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 3398
      .choose "wk" (.lit 2),   -- 3399
      .br (.ne (.var "wk") (.lit 0)) 3413,   -- 3400
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3401
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3402
      .br (.ne (.var "sn") (.var "ov")) 3407,   -- 3403
      .assign "ov" (.var "sn"),   -- 3404
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3405
      .jmp 3403,   -- 3406
      .br (.eq (.var "ov") (.lit 1)) 3410,   -- 3407
      .prim "vnode_release(cur)",   -- 3408
      .jmp 3410,   -- 3409
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3410
      .assign "cur" (.var "root"),   -- 3411
      .jmp 3413,   -- 3412
      .jmp 3424,   -- 3413
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3414
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3415
      .br (.ne (.var "sn") (.var "ov")) 3420,   -- 3416
      .assign "ov" (.var "sn"),   -- 3417
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3418
      .jmp 3416,   -- 3419
      .br (.eq (.var "ov") (.lit 1)) 3423,   -- 3420
      .prim "vnode_release(cur)",   -- 3421
      .jmp 3423,   -- 3422
      .assign "cur" (.var "w"),   -- 3423
      .jmp 3211,   -- 3424
      .br .tt 3446,   -- 3425
      .choose "lnk" (.lit 4),   -- 3426
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3427
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 3432,   -- 3428
      .choose "lnk" (.lit 4),   -- 3429
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3430
      .jmp 3428,   -- 3431
      .assign "stk" (.var "sq"),   -- 3432
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 3436,   -- 3433
      .jmp 3446,   -- 3434
      .jmp 3436,   -- 3435
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 3436
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3437
      .br (.ne (.var "sn") (.var "ov")) 3442,   -- 3438
      .assign "ov" (.var "sn"),   -- 3439
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3440
      .jmp 3438,   -- 3441
      .br (.eq (.var "ov") (.lit 1)) 3445,   -- 3442
      .prim "vnode_release(lnk)",   -- 3443
      .jmp 3445,   -- 3444
      .jmp 3425,   -- 3445
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3446
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3447
      .br (.ne (.var "sn") (.var "ov")) 3452,   -- 3448
      .assign "ov" (.var "sn"),   -- 3449
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3450
      .jmp 3448,   -- 3451
      .br (.eq (.var "ov") (.lit 1)) 3455,   -- 3452
      .prim "vnode_release(root)",   -- 3453
      .jmp 3455,   -- 3454
      .jmp 3457,   -- 3455
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3456
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 3457
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3471,   -- 3458
      .assign "v" (.var "hv"),   -- 3459
      .assign "hv" (.lit 0),   -- 3460
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3461
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3462
      .br (.ne (.var "sn") (.var "ov")) 3467,   -- 3463
      .assign "ov" (.var "sn"),   -- 3464
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3465
      .jmp 3463,   -- 3466
      .br (.eq (.var "ov") (.lit 1)) 3470,   -- 3467
      .prim "vnode_release(v)",   -- 3468
      .jmp 3470,   -- 3469
      .jmp 3471,   -- 3470
      .br (.eq (.var "r") (.lit 0)) 3474,   -- 3471
      .assign "hv" (.var "w"),   -- 3472
      .jmp 3474,   -- 3473
      .assign "h_" (.lit 0),   -- 3474
      .assign "h_" (.lit 0),   -- 3475
      .assign "h_" (.lit 0),   -- 3476
      .jmp 3478,   -- 3477
      .assign "cv" (.var "hv"),   -- 3478
      .br (.ne (.var "cv") (.sym "NULL" 0)) 3499,   -- 3479
      .choose "cr" (.lit 18446744073709551616),   -- 3480
      .assign "op" (.lit 3),   -- 3481
      .br (.ne (.var "hv") (.lit 0)) 3495,   -- 3482
      .assign "v" (.var "hv"),   -- 3483
      .assign "hv" (.lit 0),   -- 3484
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3485
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3486
      .br (.ne (.var "sn") (.var "ov")) 3491,   -- 3487
      .assign "ov" (.var "sn"),   -- 3488
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3489
      .jmp 3487,   -- 3490
      .br (.eq (.var "ov") (.lit 1)) 3494,   -- 3491
      .prim "vnode_release(v)",   -- 3492
      .jmp 3494,   -- 3493
      .jmp 3495,   -- 3494
      .assign "h_" (.lit 0),   -- 3495
      .assign "h_" (.lit 0),   -- 3496
      .assign "h_" (.lit 0),   -- 3497
      .jmp 3499,   -- 3498
      .jmp 5461,   -- 3499
      .br (.eq (.var "kind") (.lit 3)) 3889,   -- 3500
      .choose "fs" (.lit 2),   -- 3501
      .br (.eq (.var "fs") (.sym "NULL" 0)) 3505,   -- 3502
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 3503
      .jmp 3888,   -- 3504
      .assign "op" (.lit 13),   -- 3505
      .assign "ls" (.var "hv"),   -- 3506
      .assign "lk" (.lit 0),   -- 3507
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 3523,   -- 3508
      .choose "root" (.lit 4),   -- 3509
      .br (.ne (.var "root") (.lit 0)) 3513,   -- 3510
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3511
      .jmp 3513,   -- 3512
      .br (.ne (.var "root") (.sym "NULL" 0)) 3522,   -- 3513
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3518,   -- 3514
      .assign "start" (.var "ls"),   -- 3515
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3516
      .jmp 3521,   -- 3517
      .choose "start" (.lit 3),   -- 3518
      .assign "start" (.add (.var "start") (.lit 1)),   -- 3519
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3520
      .jmp 3522,   -- 3521
      .jmp 3533,   -- 3522
      .choose "m" (.lit 3),   -- 3523
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3524
      .br (.ne (.var "x") (.sym "NULL" 0)) 3528,   -- 3525
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3526
      .jmp 3528,   -- 3527
      .assign "root" (.var "x"),   -- 3528
      .br (.ne (.var "root") (.sym "NULL" 0)) 3533,   -- 3529
      .assign "start" (.var "root"),   -- 3530
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3531
      .jmp 3533,   -- 3532
      .br (.ne (.var "root") (.sym "NULL" 0)) 3796,   -- 3533
      .assign "stk" (.lit 0),   -- 3534
      .assign "cur" (.var "start"),   -- 3535
      .assign "nl" (.lit 0),   -- 3536
      .choose "wk" (.lit 2),   -- 3537
      .br (.ne (.var "wk") (.lit 0)) 3551,   -- 3538
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3539
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3540
      .br (.ne (.var "sn") (.var "ov")) 3545,   -- 3541
      .assign "ov" (.var "sn"),   -- 3542
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3543
      .jmp 3541,   -- 3544
      .br (.eq (.var "ov") (.lit 1)) 3548,   -- 3545
      .prim "vnode_release(cur)",   -- 3546
      .jmp 3548,   -- 3547
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3548
      .assign "cur" (.var "root"),   -- 3549
      .jmp 3551,   -- 3550
      .br .tt 3765,   -- 3551
      .choose "wk" (.lit 5),   -- 3552
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 3590,   -- 3553
      .choose "lnk" (.lit 4),   -- 3554
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3555
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 3560,   -- 3556
      .choose "lnk" (.lit 4),   -- 3557
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3558
      .jmp 3556,   -- 3559
      .assign "stk" (.var "sq"),   -- 3560
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 3580,   -- 3561
      .choose "nd" (.lit 2),   -- 3562
      .br (.ne (.var "nd") (.lit 0)) 3576,   -- 3563
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3564
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3565
      .br (.ne (.var "sn") (.var "ov")) 3570,   -- 3566
      .assign "ov" (.var "sn"),   -- 3567
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3568
      .jmp 3566,   -- 3569
      .br (.eq (.var "ov") (.lit 1)) 3573,   -- 3570
      .prim "vnode_release(cur)",   -- 3571
      .jmp 3573,   -- 3572
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3573
      .jmp 3765,   -- 3574
      .jmp 3579,   -- 3575
      .assign "w" (.var "cur"),   -- 3576
      .assign "r" (.lit 0),   -- 3577
      .jmp 3765,   -- 3578
      .jmp 3589,   -- 3579
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 3580
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3581
      .br (.ne (.var "sn") (.var "ov")) 3586,   -- 3582
      .assign "ov" (.var "sn"),   -- 3583
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3584
      .jmp 3582,   -- 3585
      .br (.eq (.var "ov") (.lit 1)) 3589,   -- 3586
      .prim "vnode_release(lnk)",   -- 3587
      .jmp 3589,   -- 3588
      .jmp 3764,   -- 3589
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 3603,   -- 3590
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3591
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3592
      .br (.ne (.var "sn") (.var "ov")) 3597,   -- 3593
      .assign "ov" (.var "sn"),   -- 3594
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3595
      .jmp 3593,   -- 3596
      .br (.eq (.var "ov") (.lit 1)) 3600,   -- 3597
      .prim "vnode_release(cur)",   -- 3598
      .jmp 3600,   -- 3599
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 3600
      .jmp 3765,   -- 3601
      .jmp 3603,   -- 3602
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 3616,   -- 3603
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3604
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3605
      .br (.ne (.var "sn") (.var "ov")) 3610,   -- 3606
      .assign "ov" (.var "sn"),   -- 3607
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3608
      .jmp 3606,   -- 3609
      .br (.eq (.var "ov") (.lit 1)) 3613,   -- 3610
      .prim "vnode_release(cur)",   -- 3611
      .jmp 3613,   -- 3612
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3613
      .jmp 3765,   -- 3614
      .jmp 3616,   -- 3615
      .assign "dir" (.var "cur"),   -- 3616
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 3617
      .choose "sk" (.lit 4),   -- 3618
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 3632,   -- 3619
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3620
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3621
      .br (.ne (.var "sn") (.var "ov")) 3626,   -- 3622
      .assign "ov" (.var "sn"),   -- 3623
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3624
      .jmp 3622,   -- 3625
      .br (.eq (.var "ov") (.lit 1)) 3629,   -- 3626
      .prim "vnode_release(dir)",   -- 3627
      .jmp 3629,   -- 3628
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3629
      .jmp 3699,   -- 3630
      .jmp 3632,   -- 3631
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 3637,   -- 3632
      .assign "w" (.var "dir"),   -- 3633
      .assign "r" (.lit 0),   -- 3634
      .jmp 3699,   -- 3635
      .jmp 3637,   -- 3636
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 3661,   -- 3637
      .choose "m" (.lit 3),   -- 3638
      .br (.ne (.var "m") (.sym "NULL" 0)) 3660,   -- 3639
      .load "x" (Ref.at "mcov" (.var "m")),   -- 3640
      .br (.ne (.var "x") (.sym "NULL" 0)) 3644,   -- 3641
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3642
      .jmp 3644,   -- 3643
      .assign "c" (.var "x"),   -- 3644
      .br (.ne (.var "c") (.sym "NULL" 0)) 3658,   -- 3645
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3646
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3647
      .br (.ne (.var "sn") (.var "ov")) 3652,   -- 3648
      .assign "ov" (.var "sn"),   -- 3649
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3650
      .jmp 3648,   -- 3651
      .br (.eq (.var "ov") (.lit 1)) 3655,   -- 3652
      .prim "vnode_release(dir)",   -- 3653
      .jmp 3655,   -- 3654
      .assign "dir" (.var "c"),   -- 3655
      .choose "m" (.lit 3),   -- 3656
      .jmp 3659,   -- 3657
      .assign "m" (.sym "NULL" 0),   -- 3658
      .jmp 3639,   -- 3659
      .jmp 3661,   -- 3660
      .choose "w" (.lit 4),   -- 3661
      .br (.ne (.var "w") (.lit 0)) 3666,   -- 3662
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 3663
      .assign "r" (.lit 0),   -- 3664
      .jmp 3667,   -- 3665
      .assign "r" (.lit 1),   -- 3666
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3667
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3668
      .br (.ne (.var "sn") (.var "ov")) 3673,   -- 3669
      .assign "ov" (.var "sn"),   -- 3670
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3671
      .jmp 3669,   -- 3672
      .br (.eq (.var "ov") (.lit 1)) 3676,   -- 3673
      .prim "vnode_release(dir)",   -- 3674
      .jmp 3676,   -- 3675
      .br (.ne (.var "r") (.lit 0)) 3679,   -- 3676
      .jmp 3699,   -- 3677
      .jmp 3679,   -- 3678
      .choose "m" (.lit 3),   -- 3679
      .br (.ne (.var "m") (.sym "NULL" 0)) 3699,   -- 3680
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3681
      .br (.ne (.var "x") (.sym "NULL" 0)) 3685,   -- 3682
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3683
      .jmp 3685,   -- 3684
      .assign "c" (.var "x"),   -- 3685
      .br (.ne (.var "c") (.sym "NULL" 0)) 3698,   -- 3686
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3687
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3688
      .br (.ne (.var "sn") (.var "ov")) 3693,   -- 3689
      .assign "ov" (.var "sn"),   -- 3690
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3691
      .jmp 3689,   -- 3692
      .br (.eq (.var "ov") (.lit 1)) 3696,   -- 3693
      .prim "vnode_release(w)",   -- 3694
      .jmp 3696,   -- 3695
      .assign "w" (.var "c"),   -- 3696
      .jmp 3698,   -- 3697
      .jmp 3699,   -- 3698
      .br (.ne (.var "r") (.lit 0)) 3711,   -- 3699
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3700
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3701
      .br (.ne (.var "sn") (.var "ov")) 3706,   -- 3702
      .assign "ov" (.var "sn"),   -- 3703
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3704
      .jmp 3702,   -- 3705
      .br (.eq (.var "ov") (.lit 1)) 3709,   -- 3706
      .prim "vnode_release(cur)",   -- 3707
      .jmp 3709,   -- 3708
      .jmp 3765,   -- 3709
      .jmp 3711,   -- 3710
      .choose "fol" (.lit 2),   -- 3711
      .br (.ne (.var "fol") (.lit 0)) 3754,   -- 3712
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 3713
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 3736,   -- 3714
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3715
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3716
      .br (.ne (.var "sn") (.var "ov")) 3721,   -- 3717
      .assign "ov" (.var "sn"),   -- 3718
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3719
      .jmp 3717,   -- 3720
      .br (.eq (.var "ov") (.lit 1)) 3724,   -- 3721
      .prim "vnode_release(w)",   -- 3722
      .jmp 3724,   -- 3723
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3724
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3725
      .br (.ne (.var "sn") (.var "ov")) 3730,   -- 3726
      .assign "ov" (.var "sn"),   -- 3727
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3728
      .jmp 3726,   -- 3729
      .br (.eq (.var "ov") (.lit 1)) 3733,   -- 3730
      .prim "vnode_release(cur)",   -- 3731
      .jmp 3733,   -- 3732
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 3733
      .jmp 3765,   -- 3734
      .jmp 3736,   -- 3735
      .br (.lt (.lit 3) (.var "w")) 3738,   -- 3736
      .jmp 3736,   -- 3737
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 3738
      .choose "wk" (.lit 2),   -- 3739
      .br (.ne (.var "wk") (.lit 0)) 3753,   -- 3740
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3741
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3742
      .br (.ne (.var "sn") (.var "ov")) 3747,   -- 3743
      .assign "ov" (.var "sn"),   -- 3744
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3745
      .jmp 3743,   -- 3746
      .br (.eq (.var "ov") (.lit 1)) 3750,   -- 3747
      .prim "vnode_release(cur)",   -- 3748
      .jmp 3750,   -- 3749
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3750
      .assign "cur" (.var "root"),   -- 3751
      .jmp 3753,   -- 3752
      .jmp 3764,   -- 3753
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3754
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3755
      .br (.ne (.var "sn") (.var "ov")) 3760,   -- 3756
      .assign "ov" (.var "sn"),   -- 3757
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3758
      .jmp 3756,   -- 3759
      .br (.eq (.var "ov") (.lit 1)) 3763,   -- 3760
      .prim "vnode_release(cur)",   -- 3761
      .jmp 3763,   -- 3762
      .assign "cur" (.var "w"),   -- 3763
      .jmp 3551,   -- 3764
      .br .tt 3786,   -- 3765
      .choose "lnk" (.lit 4),   -- 3766
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3767
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 3772,   -- 3768
      .choose "lnk" (.lit 4),   -- 3769
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3770
      .jmp 3768,   -- 3771
      .assign "stk" (.var "sq"),   -- 3772
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 3776,   -- 3773
      .jmp 3786,   -- 3774
      .jmp 3776,   -- 3775
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 3776
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3777
      .br (.ne (.var "sn") (.var "ov")) 3782,   -- 3778
      .assign "ov" (.var "sn"),   -- 3779
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3780
      .jmp 3778,   -- 3781
      .br (.eq (.var "ov") (.lit 1)) 3785,   -- 3782
      .prim "vnode_release(lnk)",   -- 3783
      .jmp 3785,   -- 3784
      .jmp 3765,   -- 3785
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3786
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3787
      .br (.ne (.var "sn") (.var "ov")) 3792,   -- 3788
      .assign "ov" (.var "sn"),   -- 3789
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3790
      .jmp 3788,   -- 3791
      .br (.eq (.var "ov") (.lit 1)) 3795,   -- 3792
      .prim "vnode_release(root)",   -- 3793
      .jmp 3795,   -- 3794
      .jmp 3797,   -- 3795
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3796
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 3797
      .assign "t_" (.lit 0),   -- 3798
      .br (.eq (.var "r") (.lit 0)) 3802,   -- 3799
      .assign "hv" (.var "w"),   -- 3800
      .jmp 3802,   -- 3801
      .assign "h_" (.lit 0),   -- 3802
      .assign "h_" (.lit 0),   -- 3803
      .assign "h_" (.lit 0),   -- 3804
      .assign "cv" (.var "hv"),   -- 3805
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 3888,   -- 3806
      .choose "cok" (.lit 2),   -- 3807
      .br (.eq (.var "cok") (.lit 0)) 3828,   -- 3808
      .assign "op" (.lit 3),   -- 3809
      .br (.ne (.var "hv") (.lit 0)) 3823,   -- 3810
      .assign "v" (.var "hv"),   -- 3811
      .assign "hv" (.lit 0),   -- 3812
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3813
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3814
      .br (.ne (.var "sn") (.var "ov")) 3819,   -- 3815
      .assign "ov" (.var "sn"),   -- 3816
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3817
      .jmp 3815,   -- 3818
      .br (.eq (.var "ov") (.lit 1)) 3822,   -- 3819
      .prim "vnode_release(v)",   -- 3820
      .jmp 3822,   -- 3821
      .jmp 3823,   -- 3822
      .assign "h_" (.lit 0),   -- 3823
      .assign "h_" (.lit 0),   -- 3824
      .assign "h_" (.lit 0),   -- 3825
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3826
      .jmp 3887,   -- 3827
      .assign "op" (.lit 1),   -- 3828
      .br (.ne (.var "hv") (.lit 0)) 3834,   -- 3829
      .assign "v" (.var "hv"),   -- 3830
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 3831
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 3832
      .jmp 3834,   -- 3833
      .assign "h_" (.lit 0),   -- 3834
      .assign "h_" (.lit 0),   -- 3835
      .assign "h_" (.lit 0),   -- 3836
      .assign "op" (.lit 3),   -- 3837
      .br (.ne (.var "hv") (.lit 0)) 3851,   -- 3838
      .assign "v" (.var "hv"),   -- 3839
      .assign "hv" (.lit 0),   -- 3840
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3841
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3842
      .br (.ne (.var "sn") (.var "ov")) 3847,   -- 3843
      .assign "ov" (.var "sn"),   -- 3844
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3845
      .jmp 3843,   -- 3846
      .br (.eq (.var "ov") (.lit 1)) 3850,   -- 3847
      .prim "vnode_release(v)",   -- 3848
      .jmp 3850,   -- 3849
      .jmp 3851,   -- 3850
      .assign "h_" (.lit 0),   -- 3851
      .assign "h_" (.lit 0),   -- 3852
      .assign "h_" (.lit 0),   -- 3853
      .assign "op" (.lit 2),   -- 3854
      .br (.eq (.var "hv") (.lit 0)) 3866,   -- 3855
      .choose "mv" (.lit 3),   -- 3856
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 3857
      .load "e" (Ref.at "ext" (.var "mv")),   -- 3858
      .br (.ne (.var "e") (.lit 0)) 3865,   -- 3859
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 3860
      .br (.eq (.var "ok") (.var "e")) 3864,   -- 3861
      .assign "hv" (.var "mv"),   -- 3862
      .jmp 3864,   -- 3863
      .jmp 3865,   -- 3864
      .jmp 3866,   -- 3865
      .assign "h_" (.lit 0),   -- 3866
      .assign "h_" (.lit 0),   -- 3867
      .assign "h_" (.lit 0),   -- 3868
      .assign "op" (.lit 3),   -- 3869
      .br (.ne (.var "hv") (.lit 0)) 3883,   -- 3870
      .assign "v" (.var "hv"),   -- 3871
      .assign "hv" (.lit 0),   -- 3872
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3873
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3874
      .br (.ne (.var "sn") (.var "ov")) 3879,   -- 3875
      .assign "ov" (.var "sn"),   -- 3876
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3877
      .jmp 3875,   -- 3878
      .br (.eq (.var "ov") (.lit 1)) 3882,   -- 3879
      .prim "vnode_release(v)",   -- 3880
      .jmp 3882,   -- 3881
      .jmp 3883,   -- 3882
      .assign "h_" (.lit 0),   -- 3883
      .assign "h_" (.lit 0),   -- 3884
      .assign "h_" (.lit 0),   -- 3885
      .assign "cr" (.lit 0),   -- 3886
      .jmp 3888,   -- 3887
      .jmp 5461,   -- 3888
      .br (.eq (.var "kind") (.lit 4)) 5243,   -- 3889
      .prim "(void)mode",   -- 3890
      .choose "t" (.lit 2),   -- 3891
      .br (.eq (.var "t") (.sym "NULL" 0)) 3895,   -- 3892
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 3893
      .jmp 5242,   -- 3894
      .choose "ce" (.lit 2),   -- 3895
      .br (.ne (.var "ce") (.lit 0)) 4281,   -- 3896
      .choose "a" (.lit 2),   -- 3897
      .br (.eq (.var "a") (.lit 0)) 3901,   -- 3898
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 3899
      .jmp 4280,   -- 3900
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 4203,   -- 3901
      .assign "op" (.lit 13),   -- 3902
      .assign "ls" (.var "hv"),   -- 3903
      .assign "lk" (.lit 0),   -- 3904
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 3920,   -- 3905
      .choose "root" (.lit 4),   -- 3906
      .br (.ne (.var "root") (.lit 0)) 3910,   -- 3907
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3908
      .jmp 3910,   -- 3909
      .br (.ne (.var "root") (.sym "NULL" 0)) 3919,   -- 3910
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3915,   -- 3911
      .assign "start" (.var "ls"),   -- 3912
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3913
      .jmp 3918,   -- 3914
      .choose "start" (.lit 3),   -- 3915
      .assign "start" (.add (.var "start") (.lit 1)),   -- 3916
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3917
      .jmp 3919,   -- 3918
      .jmp 3930,   -- 3919
      .choose "m" (.lit 3),   -- 3920
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3921
      .br (.ne (.var "x") (.sym "NULL" 0)) 3925,   -- 3922
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3923
      .jmp 3925,   -- 3924
      .assign "root" (.var "x"),   -- 3925
      .br (.ne (.var "root") (.sym "NULL" 0)) 3930,   -- 3926
      .assign "start" (.var "root"),   -- 3927
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3928
      .jmp 3930,   -- 3929
      .br (.ne (.var "root") (.sym "NULL" 0)) 4193,   -- 3930
      .assign "stk" (.lit 0),   -- 3931
      .assign "cur" (.var "start"),   -- 3932
      .assign "nl" (.lit 0),   -- 3933
      .choose "wk" (.lit 2),   -- 3934
      .br (.ne (.var "wk") (.lit 0)) 3948,   -- 3935
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3936
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3937
      .br (.ne (.var "sn") (.var "ov")) 3942,   -- 3938
      .assign "ov" (.var "sn"),   -- 3939
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3940
      .jmp 3938,   -- 3941
      .br (.eq (.var "ov") (.lit 1)) 3945,   -- 3942
      .prim "vnode_release(cur)",   -- 3943
      .jmp 3945,   -- 3944
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3945
      .assign "cur" (.var "root"),   -- 3946
      .jmp 3948,   -- 3947
      .br .tt 4162,   -- 3948
      .choose "wk" (.lit 5),   -- 3949
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 3987,   -- 3950
      .choose "lnk" (.lit 4),   -- 3951
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3952
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 3957,   -- 3953
      .choose "lnk" (.lit 4),   -- 3954
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 3955
      .jmp 3953,   -- 3956
      .assign "stk" (.var "sq"),   -- 3957
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 3977,   -- 3958
      .choose "nd" (.lit 2),   -- 3959
      .br (.ne (.var "nd") (.lit 0)) 3973,   -- 3960
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3961
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3962
      .br (.ne (.var "sn") (.var "ov")) 3967,   -- 3963
      .assign "ov" (.var "sn"),   -- 3964
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3965
      .jmp 3963,   -- 3966
      .br (.eq (.var "ov") (.lit 1)) 3970,   -- 3967
      .prim "vnode_release(cur)",   -- 3968
      .jmp 3970,   -- 3969
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3970
      .jmp 4162,   -- 3971
      .jmp 3976,   -- 3972
      .assign "w" (.var "cur"),   -- 3973
      .assign "r" (.lit 0),   -- 3974
      .jmp 4162,   -- 3975
      .jmp 3986,   -- 3976
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 3977
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3978
      .br (.ne (.var "sn") (.var "ov")) 3983,   -- 3979
      .assign "ov" (.var "sn"),   -- 3980
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3981
      .jmp 3979,   -- 3982
      .br (.eq (.var "ov") (.lit 1)) 3986,   -- 3983
      .prim "vnode_release(lnk)",   -- 3984
      .jmp 3986,   -- 3985
      .jmp 4161,   -- 3986
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 4000,   -- 3987
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3988
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3989
      .br (.ne (.var "sn") (.var "ov")) 3994,   -- 3990
      .assign "ov" (.var "sn"),   -- 3991
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3992
      .jmp 3990,   -- 3993
      .br (.eq (.var "ov") (.lit 1)) 3997,   -- 3994
      .prim "vnode_release(cur)",   -- 3995
      .jmp 3997,   -- 3996
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 3997
      .jmp 4162,   -- 3998
      .jmp 4000,   -- 3999
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 4013,   -- 4000
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4001
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4002
      .br (.ne (.var "sn") (.var "ov")) 4007,   -- 4003
      .assign "ov" (.var "sn"),   -- 4004
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4005
      .jmp 4003,   -- 4006
      .br (.eq (.var "ov") (.lit 1)) 4010,   -- 4007
      .prim "vnode_release(cur)",   -- 4008
      .jmp 4010,   -- 4009
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4010
      .jmp 4162,   -- 4011
      .jmp 4013,   -- 4012
      .assign "dir" (.var "cur"),   -- 4013
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 4014
      .choose "sk" (.lit 4),   -- 4015
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 4029,   -- 4016
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4017
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4018
      .br (.ne (.var "sn") (.var "ov")) 4023,   -- 4019
      .assign "ov" (.var "sn"),   -- 4020
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4021
      .jmp 4019,   -- 4022
      .br (.eq (.var "ov") (.lit 1)) 4026,   -- 4023
      .prim "vnode_release(dir)",   -- 4024
      .jmp 4026,   -- 4025
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4026
      .jmp 4096,   -- 4027
      .jmp 4029,   -- 4028
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 4034,   -- 4029
      .assign "w" (.var "dir"),   -- 4030
      .assign "r" (.lit 0),   -- 4031
      .jmp 4096,   -- 4032
      .jmp 4034,   -- 4033
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 4058,   -- 4034
      .choose "m" (.lit 3),   -- 4035
      .br (.ne (.var "m") (.sym "NULL" 0)) 4057,   -- 4036
      .load "x" (Ref.at "mcov" (.var "m")),   -- 4037
      .br (.ne (.var "x") (.sym "NULL" 0)) 4041,   -- 4038
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4039
      .jmp 4041,   -- 4040
      .assign "c" (.var "x"),   -- 4041
      .br (.ne (.var "c") (.sym "NULL" 0)) 4055,   -- 4042
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4043
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4044
      .br (.ne (.var "sn") (.var "ov")) 4049,   -- 4045
      .assign "ov" (.var "sn"),   -- 4046
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4047
      .jmp 4045,   -- 4048
      .br (.eq (.var "ov") (.lit 1)) 4052,   -- 4049
      .prim "vnode_release(dir)",   -- 4050
      .jmp 4052,   -- 4051
      .assign "dir" (.var "c"),   -- 4052
      .choose "m" (.lit 3),   -- 4053
      .jmp 4056,   -- 4054
      .assign "m" (.sym "NULL" 0),   -- 4055
      .jmp 4036,   -- 4056
      .jmp 4058,   -- 4057
      .choose "w" (.lit 4),   -- 4058
      .br (.ne (.var "w") (.lit 0)) 4063,   -- 4059
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 4060
      .assign "r" (.lit 0),   -- 4061
      .jmp 4064,   -- 4062
      .assign "r" (.lit 1),   -- 4063
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4064
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4065
      .br (.ne (.var "sn") (.var "ov")) 4070,   -- 4066
      .assign "ov" (.var "sn"),   -- 4067
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4068
      .jmp 4066,   -- 4069
      .br (.eq (.var "ov") (.lit 1)) 4073,   -- 4070
      .prim "vnode_release(dir)",   -- 4071
      .jmp 4073,   -- 4072
      .br (.ne (.var "r") (.lit 0)) 4076,   -- 4073
      .jmp 4096,   -- 4074
      .jmp 4076,   -- 4075
      .choose "m" (.lit 3),   -- 4076
      .br (.ne (.var "m") (.sym "NULL" 0)) 4096,   -- 4077
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4078
      .br (.ne (.var "x") (.sym "NULL" 0)) 4082,   -- 4079
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4080
      .jmp 4082,   -- 4081
      .assign "c" (.var "x"),   -- 4082
      .br (.ne (.var "c") (.sym "NULL" 0)) 4095,   -- 4083
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4084
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4085
      .br (.ne (.var "sn") (.var "ov")) 4090,   -- 4086
      .assign "ov" (.var "sn"),   -- 4087
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4088
      .jmp 4086,   -- 4089
      .br (.eq (.var "ov") (.lit 1)) 4093,   -- 4090
      .prim "vnode_release(w)",   -- 4091
      .jmp 4093,   -- 4092
      .assign "w" (.var "c"),   -- 4093
      .jmp 4095,   -- 4094
      .jmp 4096,   -- 4095
      .br (.ne (.var "r") (.lit 0)) 4108,   -- 4096
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4097
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4098
      .br (.ne (.var "sn") (.var "ov")) 4103,   -- 4099
      .assign "ov" (.var "sn"),   -- 4100
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4101
      .jmp 4099,   -- 4102
      .br (.eq (.var "ov") (.lit 1)) 4106,   -- 4103
      .prim "vnode_release(cur)",   -- 4104
      .jmp 4106,   -- 4105
      .jmp 4162,   -- 4106
      .jmp 4108,   -- 4107
      .choose "fol" (.lit 2),   -- 4108
      .br (.ne (.var "fol") (.lit 0)) 4151,   -- 4109
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 4110
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 4133,   -- 4111
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4112
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4113
      .br (.ne (.var "sn") (.var "ov")) 4118,   -- 4114
      .assign "ov" (.var "sn"),   -- 4115
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4116
      .jmp 4114,   -- 4117
      .br (.eq (.var "ov") (.lit 1)) 4121,   -- 4118
      .prim "vnode_release(w)",   -- 4119
      .jmp 4121,   -- 4120
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4121
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4122
      .br (.ne (.var "sn") (.var "ov")) 4127,   -- 4123
      .assign "ov" (.var "sn"),   -- 4124
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4125
      .jmp 4123,   -- 4126
      .br (.eq (.var "ov") (.lit 1)) 4130,   -- 4127
      .prim "vnode_release(cur)",   -- 4128
      .jmp 4130,   -- 4129
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 4130
      .jmp 4162,   -- 4131
      .jmp 4133,   -- 4132
      .br (.lt (.lit 3) (.var "w")) 4135,   -- 4133
      .jmp 4133,   -- 4134
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 4135
      .choose "wk" (.lit 2),   -- 4136
      .br (.ne (.var "wk") (.lit 0)) 4150,   -- 4137
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4138
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4139
      .br (.ne (.var "sn") (.var "ov")) 4144,   -- 4140
      .assign "ov" (.var "sn"),   -- 4141
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4142
      .jmp 4140,   -- 4143
      .br (.eq (.var "ov") (.lit 1)) 4147,   -- 4144
      .prim "vnode_release(cur)",   -- 4145
      .jmp 4147,   -- 4146
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4147
      .assign "cur" (.var "root"),   -- 4148
      .jmp 4150,   -- 4149
      .jmp 4161,   -- 4150
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4151
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4152
      .br (.ne (.var "sn") (.var "ov")) 4157,   -- 4153
      .assign "ov" (.var "sn"),   -- 4154
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4155
      .jmp 4153,   -- 4156
      .br (.eq (.var "ov") (.lit 1)) 4160,   -- 4157
      .prim "vnode_release(cur)",   -- 4158
      .jmp 4160,   -- 4159
      .assign "cur" (.var "w"),   -- 4160
      .jmp 3948,   -- 4161
      .br .tt 4183,   -- 4162
      .choose "lnk" (.lit 4),   -- 4163
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4164
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 4169,   -- 4165
      .choose "lnk" (.lit 4),   -- 4166
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4167
      .jmp 4165,   -- 4168
      .assign "stk" (.var "sq"),   -- 4169
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 4173,   -- 4170
      .jmp 4183,   -- 4171
      .jmp 4173,   -- 4172
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 4173
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4174
      .br (.ne (.var "sn") (.var "ov")) 4179,   -- 4175
      .assign "ov" (.var "sn"),   -- 4176
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4177
      .jmp 4175,   -- 4178
      .br (.eq (.var "ov") (.lit 1)) 4182,   -- 4179
      .prim "vnode_release(lnk)",   -- 4180
      .jmp 4182,   -- 4181
      .jmp 4162,   -- 4182
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 4183
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4184
      .br (.ne (.var "sn") (.var "ov")) 4189,   -- 4185
      .assign "ov" (.var "sn"),   -- 4186
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4187
      .jmp 4185,   -- 4188
      .br (.eq (.var "ov") (.lit 1)) 4192,   -- 4189
      .prim "vnode_release(root)",   -- 4190
      .jmp 4192,   -- 4191
      .jmp 4194,   -- 4192
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 4193
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 4194
      .assign "t_" (.lit 0),   -- 4195
      .br (.eq (.var "r") (.lit 0)) 4199,   -- 4196
      .assign "hv" (.var "w"),   -- 4197
      .jmp 4199,   -- 4198
      .assign "h_" (.lit 0),   -- 4199
      .assign "h_" (.lit 0),   -- 4200
      .assign "h_" (.lit 0),   -- 4201
      .jmp 4280,   -- 4202
      .assign "op" (.lit 7),   -- 4203
      .br (.eq (.var "hf") (.lit 0)) 4215,   -- 4204
      .choose "mf" (.lit 3),   -- 4205
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 4206
      .load "e" (Ref.at "fext" (.var "mf")),   -- 4207
      .br (.ne (.var "e") (.lit 0)) 4214,   -- 4208
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 4209
      .br (.eq (.var "ok") (.var "e")) 4213,   -- 4210
      .assign "hf" (.var "mf"),   -- 4211
      .jmp 4213,   -- 4212
      .jmp 4214,   -- 4213
      .jmp 4215,   -- 4214
      .assign "h_" (.lit 0),   -- 4215
      .assign "h_" (.lit 0),   -- 4216
      .assign "h_" (.lit 0),   -- 4217
      .assign "op" (.lit 6),   -- 4218
      .br (.ne (.var "hf") (.lit 0)) 4224,   -- 4219
      .assign "f" (.var "hf"),   -- 4220
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 4221
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 4222
      .jmp 4224,   -- 4223
      .assign "h_" (.lit 0),   -- 4224
      .assign "h_" (.lit 0),   -- 4225
      .assign "h_" (.lit 0),   -- 4226
      .assign "cf" (.var "hf"),   -- 4227
      .br (.eq (.var "cf") (.sym "NULL" 0)) 4231,   -- 4228
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 4229
      .jmp 4280,   -- 4230
      .assign "op" (.lit 9),   -- 4231
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 4240,   -- 4232
      .assign "f" (.var "hf"),   -- 4233
      .load "x" (Ref.at "fv" (.var "f")),   -- 4234
      .br (.ne (.var "x") (.sym "NULL" 0)) 4238,   -- 4235
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4236
      .jmp 4238,   -- 4237
      .assign "hv" (.var "x"),   -- 4238
      .jmp 4240,   -- 4239
      .assign "h_" (.lit 0),   -- 4240
      .assign "h_" (.lit 0),   -- 4241
      .assign "h_" (.lit 0),   -- 4242
      .assign "cv" (.var "hv"),   -- 4243
      .br (.eq (.var "cv") (.sym "NULL" 0)) 4247,   -- 4244
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 4245
      .jmp 4249,   -- 4246
      .assign "cr" (.lit 0),   -- 4247
      .assign "g_" (.lit 0),   -- 4248
      .assign "op" (.lit 8),   -- 4249
      .br (.ne (.var "hf") (.lit 0)) 4277,   -- 4250
      .assign "f" (.var "hf"),   -- 4251
      .assign "hf" (.lit 0),   -- 4252
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 4253
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4254
      .br (.ne (.var "sn") (.var "ov")) 4259,   -- 4255
      .assign "ov" (.var "sn"),   -- 4256
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4257
      .jmp 4255,   -- 4258
      .br (.ne (.var "ov") (.lit 1)) 4262,   -- 4259
      .jmp 4276,   -- 4260
      .jmp 4262,   -- 4261
      .prim "file_release(f)",   -- 4262
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 4263
      .br (.ne (.var "x") (.sym "NULL" 0)) 4275,   -- 4264
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 4265
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4266
      .br (.ne (.var "sn") (.var "ov")) 4271,   -- 4267
      .assign "ov" (.var "sn"),   -- 4268
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4269
      .jmp 4267,   -- 4270
      .br (.eq (.var "ov") (.lit 1)) 4274,   -- 4271
      .prim "vnode_release(x)",   -- 4272
      .jmp 4274,   -- 4273
      .jmp 4275,   -- 4274
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 4275
      .jmp 4277,   -- 4276
      .assign "h_" (.lit 0),   -- 4277
      .assign "h_" (.lit 0),   -- 4278
      .assign "h_" (.lit 0),   -- 4279
      .jmp 5000,   -- 4280
      .choose "b" (.lit 2),   -- 4281
      .br (.ne (.var "b") (.lit 0)) 4584,   -- 4282
      .assign "op" (.lit 13),   -- 4283
      .assign "ls" (.var "hv"),   -- 4284
      .assign "lk" (.lit 0),   -- 4285
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 4301,   -- 4286
      .choose "root" (.lit 4),   -- 4287
      .br (.ne (.var "root") (.lit 0)) 4291,   -- 4288
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4289
      .jmp 4291,   -- 4290
      .br (.ne (.var "root") (.sym "NULL" 0)) 4300,   -- 4291
      .br (.ne (.var "ls") (.sym "NULL" 0)) 4296,   -- 4292
      .assign "start" (.var "ls"),   -- 4293
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4294
      .jmp 4299,   -- 4295
      .choose "start" (.lit 3),   -- 4296
      .assign "start" (.add (.var "start") (.lit 1)),   -- 4297
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4298
      .jmp 4300,   -- 4299
      .jmp 4311,   -- 4300
      .choose "m" (.lit 3),   -- 4301
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4302
      .br (.ne (.var "x") (.sym "NULL" 0)) 4306,   -- 4303
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4304
      .jmp 4306,   -- 4305
      .assign "root" (.var "x"),   -- 4306
      .br (.ne (.var "root") (.sym "NULL" 0)) 4311,   -- 4307
      .assign "start" (.var "root"),   -- 4308
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4309
      .jmp 4311,   -- 4310
      .br (.ne (.var "root") (.sym "NULL" 0)) 4574,   -- 4311
      .assign "stk" (.lit 0),   -- 4312
      .assign "cur" (.var "start"),   -- 4313
      .assign "nl" (.lit 0),   -- 4314
      .choose "wk" (.lit 2),   -- 4315
      .br (.ne (.var "wk") (.lit 0)) 4329,   -- 4316
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4317
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4318
      .br (.ne (.var "sn") (.var "ov")) 4323,   -- 4319
      .assign "ov" (.var "sn"),   -- 4320
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4321
      .jmp 4319,   -- 4322
      .br (.eq (.var "ov") (.lit 1)) 4326,   -- 4323
      .prim "vnode_release(cur)",   -- 4324
      .jmp 4326,   -- 4325
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4326
      .assign "cur" (.var "root"),   -- 4327
      .jmp 4329,   -- 4328
      .br .tt 4543,   -- 4329
      .choose "wk" (.lit 5),   -- 4330
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 4368,   -- 4331
      .choose "lnk" (.lit 4),   -- 4332
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4333
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 4338,   -- 4334
      .choose "lnk" (.lit 4),   -- 4335
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4336
      .jmp 4334,   -- 4337
      .assign "stk" (.var "sq"),   -- 4338
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 4358,   -- 4339
      .choose "nd" (.lit 2),   -- 4340
      .br (.ne (.var "nd") (.lit 0)) 4354,   -- 4341
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4342
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4343
      .br (.ne (.var "sn") (.var "ov")) 4348,   -- 4344
      .assign "ov" (.var "sn"),   -- 4345
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4346
      .jmp 4344,   -- 4347
      .br (.eq (.var "ov") (.lit 1)) 4351,   -- 4348
      .prim "vnode_release(cur)",   -- 4349
      .jmp 4351,   -- 4350
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4351
      .jmp 4543,   -- 4352
      .jmp 4357,   -- 4353
      .assign "w" (.var "cur"),   -- 4354
      .assign "r" (.lit 0),   -- 4355
      .jmp 4543,   -- 4356
      .jmp 4367,   -- 4357
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 4358
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4359
      .br (.ne (.var "sn") (.var "ov")) 4364,   -- 4360
      .assign "ov" (.var "sn"),   -- 4361
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4362
      .jmp 4360,   -- 4363
      .br (.eq (.var "ov") (.lit 1)) 4367,   -- 4364
      .prim "vnode_release(lnk)",   -- 4365
      .jmp 4367,   -- 4366
      .jmp 4542,   -- 4367
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 4381,   -- 4368
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4369
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4370
      .br (.ne (.var "sn") (.var "ov")) 4375,   -- 4371
      .assign "ov" (.var "sn"),   -- 4372
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4373
      .jmp 4371,   -- 4374
      .br (.eq (.var "ov") (.lit 1)) 4378,   -- 4375
      .prim "vnode_release(cur)",   -- 4376
      .jmp 4378,   -- 4377
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 4378
      .jmp 4543,   -- 4379
      .jmp 4381,   -- 4380
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 4394,   -- 4381
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4382
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4383
      .br (.ne (.var "sn") (.var "ov")) 4388,   -- 4384
      .assign "ov" (.var "sn"),   -- 4385
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4386
      .jmp 4384,   -- 4387
      .br (.eq (.var "ov") (.lit 1)) 4391,   -- 4388
      .prim "vnode_release(cur)",   -- 4389
      .jmp 4391,   -- 4390
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4391
      .jmp 4543,   -- 4392
      .jmp 4394,   -- 4393
      .assign "dir" (.var "cur"),   -- 4394
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 4395
      .choose "sk" (.lit 4),   -- 4396
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 4410,   -- 4397
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4398
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4399
      .br (.ne (.var "sn") (.var "ov")) 4404,   -- 4400
      .assign "ov" (.var "sn"),   -- 4401
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4402
      .jmp 4400,   -- 4403
      .br (.eq (.var "ov") (.lit 1)) 4407,   -- 4404
      .prim "vnode_release(dir)",   -- 4405
      .jmp 4407,   -- 4406
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4407
      .jmp 4477,   -- 4408
      .jmp 4410,   -- 4409
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 4415,   -- 4410
      .assign "w" (.var "dir"),   -- 4411
      .assign "r" (.lit 0),   -- 4412
      .jmp 4477,   -- 4413
      .jmp 4415,   -- 4414
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 4439,   -- 4415
      .choose "m" (.lit 3),   -- 4416
      .br (.ne (.var "m") (.sym "NULL" 0)) 4438,   -- 4417
      .load "x" (Ref.at "mcov" (.var "m")),   -- 4418
      .br (.ne (.var "x") (.sym "NULL" 0)) 4422,   -- 4419
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4420
      .jmp 4422,   -- 4421
      .assign "c" (.var "x"),   -- 4422
      .br (.ne (.var "c") (.sym "NULL" 0)) 4436,   -- 4423
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4424
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4425
      .br (.ne (.var "sn") (.var "ov")) 4430,   -- 4426
      .assign "ov" (.var "sn"),   -- 4427
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4428
      .jmp 4426,   -- 4429
      .br (.eq (.var "ov") (.lit 1)) 4433,   -- 4430
      .prim "vnode_release(dir)",   -- 4431
      .jmp 4433,   -- 4432
      .assign "dir" (.var "c"),   -- 4433
      .choose "m" (.lit 3),   -- 4434
      .jmp 4437,   -- 4435
      .assign "m" (.sym "NULL" 0),   -- 4436
      .jmp 4417,   -- 4437
      .jmp 4439,   -- 4438
      .choose "w" (.lit 4),   -- 4439
      .br (.ne (.var "w") (.lit 0)) 4444,   -- 4440
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 4441
      .assign "r" (.lit 0),   -- 4442
      .jmp 4445,   -- 4443
      .assign "r" (.lit 1),   -- 4444
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4445
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4446
      .br (.ne (.var "sn") (.var "ov")) 4451,   -- 4447
      .assign "ov" (.var "sn"),   -- 4448
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4449
      .jmp 4447,   -- 4450
      .br (.eq (.var "ov") (.lit 1)) 4454,   -- 4451
      .prim "vnode_release(dir)",   -- 4452
      .jmp 4454,   -- 4453
      .br (.ne (.var "r") (.lit 0)) 4457,   -- 4454
      .jmp 4477,   -- 4455
      .jmp 4457,   -- 4456
      .choose "m" (.lit 3),   -- 4457
      .br (.ne (.var "m") (.sym "NULL" 0)) 4477,   -- 4458
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4459
      .br (.ne (.var "x") (.sym "NULL" 0)) 4463,   -- 4460
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4461
      .jmp 4463,   -- 4462
      .assign "c" (.var "x"),   -- 4463
      .br (.ne (.var "c") (.sym "NULL" 0)) 4476,   -- 4464
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4465
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4466
      .br (.ne (.var "sn") (.var "ov")) 4471,   -- 4467
      .assign "ov" (.var "sn"),   -- 4468
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4469
      .jmp 4467,   -- 4470
      .br (.eq (.var "ov") (.lit 1)) 4474,   -- 4471
      .prim "vnode_release(w)",   -- 4472
      .jmp 4474,   -- 4473
      .assign "w" (.var "c"),   -- 4474
      .jmp 4476,   -- 4475
      .jmp 4477,   -- 4476
      .br (.ne (.var "r") (.lit 0)) 4489,   -- 4477
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4478
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4479
      .br (.ne (.var "sn") (.var "ov")) 4484,   -- 4480
      .assign "ov" (.var "sn"),   -- 4481
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4482
      .jmp 4480,   -- 4483
      .br (.eq (.var "ov") (.lit 1)) 4487,   -- 4484
      .prim "vnode_release(cur)",   -- 4485
      .jmp 4487,   -- 4486
      .jmp 4543,   -- 4487
      .jmp 4489,   -- 4488
      .choose "fol" (.lit 2),   -- 4489
      .br (.ne (.var "fol") (.lit 0)) 4532,   -- 4490
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 4491
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 4514,   -- 4492
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4493
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4494
      .br (.ne (.var "sn") (.var "ov")) 4499,   -- 4495
      .assign "ov" (.var "sn"),   -- 4496
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4497
      .jmp 4495,   -- 4498
      .br (.eq (.var "ov") (.lit 1)) 4502,   -- 4499
      .prim "vnode_release(w)",   -- 4500
      .jmp 4502,   -- 4501
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4502
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4503
      .br (.ne (.var "sn") (.var "ov")) 4508,   -- 4504
      .assign "ov" (.var "sn"),   -- 4505
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4506
      .jmp 4504,   -- 4507
      .br (.eq (.var "ov") (.lit 1)) 4511,   -- 4508
      .prim "vnode_release(cur)",   -- 4509
      .jmp 4511,   -- 4510
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 4511
      .jmp 4543,   -- 4512
      .jmp 4514,   -- 4513
      .br (.lt (.lit 3) (.var "w")) 4516,   -- 4514
      .jmp 4514,   -- 4515
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 4516
      .choose "wk" (.lit 2),   -- 4517
      .br (.ne (.var "wk") (.lit 0)) 4531,   -- 4518
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4519
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4520
      .br (.ne (.var "sn") (.var "ov")) 4525,   -- 4521
      .assign "ov" (.var "sn"),   -- 4522
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4523
      .jmp 4521,   -- 4524
      .br (.eq (.var "ov") (.lit 1)) 4528,   -- 4525
      .prim "vnode_release(cur)",   -- 4526
      .jmp 4528,   -- 4527
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4528
      .assign "cur" (.var "root"),   -- 4529
      .jmp 4531,   -- 4530
      .jmp 4542,   -- 4531
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4532
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4533
      .br (.ne (.var "sn") (.var "ov")) 4538,   -- 4534
      .assign "ov" (.var "sn"),   -- 4535
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4536
      .jmp 4534,   -- 4537
      .br (.eq (.var "ov") (.lit 1)) 4541,   -- 4538
      .prim "vnode_release(cur)",   -- 4539
      .jmp 4541,   -- 4540
      .assign "cur" (.var "w"),   -- 4541
      .jmp 4329,   -- 4542
      .br .tt 4564,   -- 4543
      .choose "lnk" (.lit 4),   -- 4544
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4545
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 4550,   -- 4546
      .choose "lnk" (.lit 4),   -- 4547
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4548
      .jmp 4546,   -- 4549
      .assign "stk" (.var "sq"),   -- 4550
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 4554,   -- 4551
      .jmp 4564,   -- 4552
      .jmp 4554,   -- 4553
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 4554
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4555
      .br (.ne (.var "sn") (.var "ov")) 4560,   -- 4556
      .assign "ov" (.var "sn"),   -- 4557
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4558
      .jmp 4556,   -- 4559
      .br (.eq (.var "ov") (.lit 1)) 4563,   -- 4560
      .prim "vnode_release(lnk)",   -- 4561
      .jmp 4563,   -- 4562
      .jmp 4543,   -- 4563
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 4564
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4565
      .br (.ne (.var "sn") (.var "ov")) 4570,   -- 4566
      .assign "ov" (.var "sn"),   -- 4567
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4568
      .jmp 4566,   -- 4569
      .br (.eq (.var "ov") (.lit 1)) 4573,   -- 4570
      .prim "vnode_release(root)",   -- 4571
      .jmp 4573,   -- 4572
      .jmp 4575,   -- 4573
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 4574
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 4575
      .assign "t_" (.lit 0),   -- 4576
      .br (.eq (.var "r") (.lit 0)) 4580,   -- 4577
      .assign "hv" (.var "w"),   -- 4578
      .jmp 4580,   -- 4579
      .assign "h_" (.lit 0),   -- 4580
      .assign "h_" (.lit 0),   -- 4581
      .assign "h_" (.lit 0),   -- 4582
      .jmp 5000,   -- 4583
      .assign "g_" (.lit 0),   -- 4584
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 4588,   -- 4585
      .assign "cr" (.lit 0),   -- 4586
      .jmp 4686,   -- 4587
      .assign "op" (.lit 7),   -- 4588
      .br (.eq (.var "hf") (.lit 0)) 4600,   -- 4589
      .choose "mf" (.lit 3),   -- 4590
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 4591
      .load "e" (Ref.at "fext" (.var "mf")),   -- 4592
      .br (.ne (.var "e") (.lit 0)) 4599,   -- 4593
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 4594
      .br (.eq (.var "ok") (.var "e")) 4598,   -- 4595
      .assign "hf" (.var "mf"),   -- 4596
      .jmp 4598,   -- 4597
      .jmp 4599,   -- 4598
      .jmp 4600,   -- 4599
      .assign "h_" (.lit 0),   -- 4600
      .assign "h_" (.lit 0),   -- 4601
      .assign "h_" (.lit 0),   -- 4602
      .assign "op" (.lit 6),   -- 4603
      .br (.ne (.var "hf") (.lit 0)) 4609,   -- 4604
      .assign "f" (.var "hf"),   -- 4605
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 4606
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 4607
      .jmp 4609,   -- 4608
      .assign "h_" (.lit 0),   -- 4609
      .assign "h_" (.lit 0),   -- 4610
      .assign "h_" (.lit 0),   -- 4611
      .assign "cf" (.var "hf"),   -- 4612
      .br (.eq (.var "cf") (.sym "NULL" 0)) 4616,   -- 4613
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 4614
      .jmp 4686,   -- 4615
      .assign "cr" (.lit 0),   -- 4616
      .assign "op" (.lit 9),   -- 4617
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 4626,   -- 4618
      .assign "f" (.var "hf"),   -- 4619
      .load "x" (Ref.at "fv" (.var "f")),   -- 4620
      .br (.ne (.var "x") (.sym "NULL" 0)) 4624,   -- 4621
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4622
      .jmp 4624,   -- 4623
      .assign "hv" (.var "x"),   -- 4624
      .jmp 4626,   -- 4625
      .assign "h_" (.lit 0),   -- 4626
      .assign "h_" (.lit 0),   -- 4627
      .assign "h_" (.lit 0),   -- 4628
      .assign "cv" (.var "hv"),   -- 4629
      .br (.eq (.var "cv") (.sym "NULL" 0)) 4633,   -- 4630
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 4631
      .jmp 4655,   -- 4632
      .choose "d" (.lit 2),   -- 4633
      .br (.eq (.var "d") (.lit 0)) 4654,   -- 4634
      .assign "op" (.lit 3),   -- 4635
      .br (.ne (.var "hv") (.lit 0)) 4649,   -- 4636
      .assign "v" (.var "hv"),   -- 4637
      .assign "hv" (.lit 0),   -- 4638
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 4639
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4640
      .br (.ne (.var "sn") (.var "ov")) 4645,   -- 4641
      .assign "ov" (.var "sn"),   -- 4642
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4643
      .jmp 4641,   -- 4644
      .br (.eq (.var "ov") (.lit 1)) 4648,   -- 4645
      .prim "vnode_release(v)",   -- 4646
      .jmp 4648,   -- 4647
      .jmp 4649,   -- 4648
      .assign "h_" (.lit 0),   -- 4649
      .assign "h_" (.lit 0),   -- 4650
      .assign "h_" (.lit 0),   -- 4651
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 4652
      .jmp 4655,   -- 4653
      .assign "g_" (.lit 0),   -- 4654
      .assign "op" (.lit 8),   -- 4655
      .br (.ne (.var "hf") (.lit 0)) 4683,   -- 4656
      .assign "f" (.var "hf"),   -- 4657
      .assign "hf" (.lit 0),   -- 4658
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 4659
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4660
      .br (.ne (.var "sn") (.var "ov")) 4665,   -- 4661
      .assign "ov" (.var "sn"),   -- 4662
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4663
      .jmp 4661,   -- 4664
      .br (.ne (.var "ov") (.lit 1)) 4668,   -- 4665
      .jmp 4682,   -- 4666
      .jmp 4668,   -- 4667
      .prim "file_release(f)",   -- 4668
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 4669
      .br (.ne (.var "x") (.sym "NULL" 0)) 4681,   -- 4670
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 4671
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4672
      .br (.ne (.var "sn") (.var "ov")) 4677,   -- 4673
      .assign "ov" (.var "sn"),   -- 4674
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4675
      .jmp 4673,   -- 4676
      .br (.eq (.var "ov") (.lit 1)) 4680,   -- 4677
      .prim "vnode_release(x)",   -- 4678
      .jmp 4680,   -- 4679
      .jmp 4681,   -- 4680
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 4681
      .jmp 4683,   -- 4682
      .assign "h_" (.lit 0),   -- 4683
      .assign "h_" (.lit 0),   -- 4684
      .assign "h_" (.lit 0),   -- 4685
      .br (.eq (.var "cr") (.lit 0)) 5000,   -- 4686
      .assign "op" (.lit 13),   -- 4687
      .assign "ls" (.var "hv"),   -- 4688
      .assign "lk" (.lit 0),   -- 4689
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 4705,   -- 4690
      .choose "root" (.lit 4),   -- 4691
      .br (.ne (.var "root") (.lit 0)) 4695,   -- 4692
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4693
      .jmp 4695,   -- 4694
      .br (.ne (.var "root") (.sym "NULL" 0)) 4704,   -- 4695
      .br (.ne (.var "ls") (.sym "NULL" 0)) 4700,   -- 4696
      .assign "start" (.var "ls"),   -- 4697
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4698
      .jmp 4703,   -- 4699
      .choose "start" (.lit 3),   -- 4700
      .assign "start" (.add (.var "start") (.lit 1)),   -- 4701
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4702
      .jmp 4704,   -- 4703
      .jmp 4715,   -- 4704
      .choose "m" (.lit 3),   -- 4705
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4706
      .br (.ne (.var "x") (.sym "NULL" 0)) 4710,   -- 4707
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4708
      .jmp 4710,   -- 4709
      .assign "root" (.var "x"),   -- 4710
      .br (.ne (.var "root") (.sym "NULL" 0)) 4715,   -- 4711
      .assign "start" (.var "root"),   -- 4712
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4713
      .jmp 4715,   -- 4714
      .br (.ne (.var "root") (.sym "NULL" 0)) 4978,   -- 4715
      .assign "stk" (.lit 0),   -- 4716
      .assign "cur" (.var "start"),   -- 4717
      .assign "nl" (.lit 0),   -- 4718
      .choose "wk" (.lit 2),   -- 4719
      .br (.ne (.var "wk") (.lit 0)) 4733,   -- 4720
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4721
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4722
      .br (.ne (.var "sn") (.var "ov")) 4727,   -- 4723
      .assign "ov" (.var "sn"),   -- 4724
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4725
      .jmp 4723,   -- 4726
      .br (.eq (.var "ov") (.lit 1)) 4730,   -- 4727
      .prim "vnode_release(cur)",   -- 4728
      .jmp 4730,   -- 4729
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4730
      .assign "cur" (.var "root"),   -- 4731
      .jmp 4733,   -- 4732
      .br .tt 4947,   -- 4733
      .choose "wk" (.lit 5),   -- 4734
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 4772,   -- 4735
      .choose "lnk" (.lit 4),   -- 4736
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4737
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 4742,   -- 4738
      .choose "lnk" (.lit 4),   -- 4739
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4740
      .jmp 4738,   -- 4741
      .assign "stk" (.var "sq"),   -- 4742
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 4762,   -- 4743
      .choose "nd" (.lit 2),   -- 4744
      .br (.ne (.var "nd") (.lit 0)) 4758,   -- 4745
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4746
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4747
      .br (.ne (.var "sn") (.var "ov")) 4752,   -- 4748
      .assign "ov" (.var "sn"),   -- 4749
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4750
      .jmp 4748,   -- 4751
      .br (.eq (.var "ov") (.lit 1)) 4755,   -- 4752
      .prim "vnode_release(cur)",   -- 4753
      .jmp 4755,   -- 4754
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4755
      .jmp 4947,   -- 4756
      .jmp 4761,   -- 4757
      .assign "w" (.var "cur"),   -- 4758
      .assign "r" (.lit 0),   -- 4759
      .jmp 4947,   -- 4760
      .jmp 4771,   -- 4761
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 4762
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4763
      .br (.ne (.var "sn") (.var "ov")) 4768,   -- 4764
      .assign "ov" (.var "sn"),   -- 4765
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4766
      .jmp 4764,   -- 4767
      .br (.eq (.var "ov") (.lit 1)) 4771,   -- 4768
      .prim "vnode_release(lnk)",   -- 4769
      .jmp 4771,   -- 4770
      .jmp 4946,   -- 4771
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 4785,   -- 4772
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4773
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4774
      .br (.ne (.var "sn") (.var "ov")) 4779,   -- 4775
      .assign "ov" (.var "sn"),   -- 4776
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4777
      .jmp 4775,   -- 4778
      .br (.eq (.var "ov") (.lit 1)) 4782,   -- 4779
      .prim "vnode_release(cur)",   -- 4780
      .jmp 4782,   -- 4781
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 4782
      .jmp 4947,   -- 4783
      .jmp 4785,   -- 4784
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 4798,   -- 4785
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4786
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4787
      .br (.ne (.var "sn") (.var "ov")) 4792,   -- 4788
      .assign "ov" (.var "sn"),   -- 4789
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4790
      .jmp 4788,   -- 4791
      .br (.eq (.var "ov") (.lit 1)) 4795,   -- 4792
      .prim "vnode_release(cur)",   -- 4793
      .jmp 4795,   -- 4794
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4795
      .jmp 4947,   -- 4796
      .jmp 4798,   -- 4797
      .assign "dir" (.var "cur"),   -- 4798
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 4799
      .choose "sk" (.lit 4),   -- 4800
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 4814,   -- 4801
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4802
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4803
      .br (.ne (.var "sn") (.var "ov")) 4808,   -- 4804
      .assign "ov" (.var "sn"),   -- 4805
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4806
      .jmp 4804,   -- 4807
      .br (.eq (.var "ov") (.lit 1)) 4811,   -- 4808
      .prim "vnode_release(dir)",   -- 4809
      .jmp 4811,   -- 4810
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4811
      .jmp 4881,   -- 4812
      .jmp 4814,   -- 4813
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 4819,   -- 4814
      .assign "w" (.var "dir"),   -- 4815
      .assign "r" (.lit 0),   -- 4816
      .jmp 4881,   -- 4817
      .jmp 4819,   -- 4818
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 4843,   -- 4819
      .choose "m" (.lit 3),   -- 4820
      .br (.ne (.var "m") (.sym "NULL" 0)) 4842,   -- 4821
      .load "x" (Ref.at "mcov" (.var "m")),   -- 4822
      .br (.ne (.var "x") (.sym "NULL" 0)) 4826,   -- 4823
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4824
      .jmp 4826,   -- 4825
      .assign "c" (.var "x"),   -- 4826
      .br (.ne (.var "c") (.sym "NULL" 0)) 4840,   -- 4827
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4828
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4829
      .br (.ne (.var "sn") (.var "ov")) 4834,   -- 4830
      .assign "ov" (.var "sn"),   -- 4831
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4832
      .jmp 4830,   -- 4833
      .br (.eq (.var "ov") (.lit 1)) 4837,   -- 4834
      .prim "vnode_release(dir)",   -- 4835
      .jmp 4837,   -- 4836
      .assign "dir" (.var "c"),   -- 4837
      .choose "m" (.lit 3),   -- 4838
      .jmp 4841,   -- 4839
      .assign "m" (.sym "NULL" 0),   -- 4840
      .jmp 4821,   -- 4841
      .jmp 4843,   -- 4842
      .choose "w" (.lit 4),   -- 4843
      .br (.ne (.var "w") (.lit 0)) 4848,   -- 4844
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 4845
      .assign "r" (.lit 0),   -- 4846
      .jmp 4849,   -- 4847
      .assign "r" (.lit 1),   -- 4848
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4849
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4850
      .br (.ne (.var "sn") (.var "ov")) 4855,   -- 4851
      .assign "ov" (.var "sn"),   -- 4852
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4853
      .jmp 4851,   -- 4854
      .br (.eq (.var "ov") (.lit 1)) 4858,   -- 4855
      .prim "vnode_release(dir)",   -- 4856
      .jmp 4858,   -- 4857
      .br (.ne (.var "r") (.lit 0)) 4861,   -- 4858
      .jmp 4881,   -- 4859
      .jmp 4861,   -- 4860
      .choose "m" (.lit 3),   -- 4861
      .br (.ne (.var "m") (.sym "NULL" 0)) 4881,   -- 4862
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4863
      .br (.ne (.var "x") (.sym "NULL" 0)) 4867,   -- 4864
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4865
      .jmp 4867,   -- 4866
      .assign "c" (.var "x"),   -- 4867
      .br (.ne (.var "c") (.sym "NULL" 0)) 4880,   -- 4868
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4869
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4870
      .br (.ne (.var "sn") (.var "ov")) 4875,   -- 4871
      .assign "ov" (.var "sn"),   -- 4872
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4873
      .jmp 4871,   -- 4874
      .br (.eq (.var "ov") (.lit 1)) 4878,   -- 4875
      .prim "vnode_release(w)",   -- 4876
      .jmp 4878,   -- 4877
      .assign "w" (.var "c"),   -- 4878
      .jmp 4880,   -- 4879
      .jmp 4881,   -- 4880
      .br (.ne (.var "r") (.lit 0)) 4893,   -- 4881
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4882
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4883
      .br (.ne (.var "sn") (.var "ov")) 4888,   -- 4884
      .assign "ov" (.var "sn"),   -- 4885
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4886
      .jmp 4884,   -- 4887
      .br (.eq (.var "ov") (.lit 1)) 4891,   -- 4888
      .prim "vnode_release(cur)",   -- 4889
      .jmp 4891,   -- 4890
      .jmp 4947,   -- 4891
      .jmp 4893,   -- 4892
      .choose "fol" (.lit 2),   -- 4893
      .br (.ne (.var "fol") (.lit 0)) 4936,   -- 4894
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 4895
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 4918,   -- 4896
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4897
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4898
      .br (.ne (.var "sn") (.var "ov")) 4903,   -- 4899
      .assign "ov" (.var "sn"),   -- 4900
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4901
      .jmp 4899,   -- 4902
      .br (.eq (.var "ov") (.lit 1)) 4906,   -- 4903
      .prim "vnode_release(w)",   -- 4904
      .jmp 4906,   -- 4905
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4906
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4907
      .br (.ne (.var "sn") (.var "ov")) 4912,   -- 4908
      .assign "ov" (.var "sn"),   -- 4909
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4910
      .jmp 4908,   -- 4911
      .br (.eq (.var "ov") (.lit 1)) 4915,   -- 4912
      .prim "vnode_release(cur)",   -- 4913
      .jmp 4915,   -- 4914
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 4915
      .jmp 4947,   -- 4916
      .jmp 4918,   -- 4917
      .br (.lt (.lit 3) (.var "w")) 4920,   -- 4918
      .jmp 4918,   -- 4919
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 4920
      .choose "wk" (.lit 2),   -- 4921
      .br (.ne (.var "wk") (.lit 0)) 4935,   -- 4922
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4923
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4924
      .br (.ne (.var "sn") (.var "ov")) 4929,   -- 4925
      .assign "ov" (.var "sn"),   -- 4926
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4927
      .jmp 4925,   -- 4928
      .br (.eq (.var "ov") (.lit 1)) 4932,   -- 4929
      .prim "vnode_release(cur)",   -- 4930
      .jmp 4932,   -- 4931
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4932
      .assign "cur" (.var "root"),   -- 4933
      .jmp 4935,   -- 4934
      .jmp 4946,   -- 4935
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4936
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4937
      .br (.ne (.var "sn") (.var "ov")) 4942,   -- 4938
      .assign "ov" (.var "sn"),   -- 4939
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4940
      .jmp 4938,   -- 4941
      .br (.eq (.var "ov") (.lit 1)) 4945,   -- 4942
      .prim "vnode_release(cur)",   -- 4943
      .jmp 4945,   -- 4944
      .assign "cur" (.var "w"),   -- 4945
      .jmp 4733,   -- 4946
      .br .tt 4968,   -- 4947
      .choose "lnk" (.lit 4),   -- 4948
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4949
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 4954,   -- 4950
      .choose "lnk" (.lit 4),   -- 4951
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 4952
      .jmp 4950,   -- 4953
      .assign "stk" (.var "sq"),   -- 4954
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 4958,   -- 4955
      .jmp 4968,   -- 4956
      .jmp 4958,   -- 4957
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 4958
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4959
      .br (.ne (.var "sn") (.var "ov")) 4964,   -- 4960
      .assign "ov" (.var "sn"),   -- 4961
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4962
      .jmp 4960,   -- 4963
      .br (.eq (.var "ov") (.lit 1)) 4967,   -- 4964
      .prim "vnode_release(lnk)",   -- 4965
      .jmp 4967,   -- 4966
      .jmp 4947,   -- 4967
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 4968
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4969
      .br (.ne (.var "sn") (.var "ov")) 4974,   -- 4970
      .assign "ov" (.var "sn"),   -- 4971
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4972
      .jmp 4970,   -- 4973
      .br (.eq (.var "ov") (.lit 1)) 4977,   -- 4974
      .prim "vnode_release(root)",   -- 4975
      .jmp 4977,   -- 4976
      .jmp 4979,   -- 4977
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 4978
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 4979
      .br (.ne (.var "ls") (.sym "NULL" 0)) 4993,   -- 4980
      .assign "v" (.var "hv"),   -- 4981
      .assign "hv" (.lit 0),   -- 4982
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 4983
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4984
      .br (.ne (.var "sn") (.var "ov")) 4989,   -- 4985
      .assign "ov" (.var "sn"),   -- 4986
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4987
      .jmp 4985,   -- 4988
      .br (.eq (.var "ov") (.lit 1)) 4992,   -- 4989
      .prim "vnode_release(v)",   -- 4990
      .jmp 4992,   -- 4991
      .jmp 4993,   -- 4992
      .br (.eq (.var "r") (.lit 0)) 4996,   -- 4993
      .assign "hv" (.var "w"),   -- 4994
      .jmp 4996,   -- 4995
      .assign "h_" (.lit 0),   -- 4996
      .assign "h_" (.lit 0),   -- 4997
      .assign "h_" (.lit 0),   -- 4998
      .jmp 5000,   -- 4999
      .assign "cv" (.var "hv"),   -- 5000
      .br (.ne (.var "cv") (.sym "NULL" 0)) 5236,   -- 5001
      .choose "cok" (.lit 2),   -- 5002
      .br (.ne (.var "cok") (.lit 0)) 5023,   -- 5003
      .assign "op" (.lit 3),   -- 5004
      .br (.ne (.var "hv") (.lit 0)) 5018,   -- 5005
      .assign "v" (.var "hv"),   -- 5006
      .assign "hv" (.lit 0),   -- 5007
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5008
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5009
      .br (.ne (.var "sn") (.var "ov")) 5014,   -- 5010
      .assign "ov" (.var "sn"),   -- 5011
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5012
      .jmp 5010,   -- 5013
      .br (.eq (.var "ov") (.lit 1)) 5017,   -- 5014
      .prim "vnode_release(v)",   -- 5015
      .jmp 5017,   -- 5016
      .jmp 5018,   -- 5017
      .assign "h_" (.lit 0),   -- 5018
      .assign "h_" (.lit 0),   -- 5019
      .assign "h_" (.lit 0),   -- 5020
      .assign "cr" (.sym "ERR(EEXIST)" 18446744073709551599),   -- 5021
      .jmp 5235,   -- 5022
      .choose "cok" (.lit 2),   -- 5023
      .br (.ne (.var "cok") (.lit 0)) 5044,   -- 5024
      .assign "op" (.lit 3),   -- 5025
      .br (.ne (.var "hv") (.lit 0)) 5039,   -- 5026
      .assign "v" (.var "hv"),   -- 5027
      .assign "hv" (.lit 0),   -- 5028
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5029
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5030
      .br (.ne (.var "sn") (.var "ov")) 5035,   -- 5031
      .assign "ov" (.var "sn"),   -- 5032
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5033
      .jmp 5031,   -- 5034
      .br (.eq (.var "ov") (.lit 1)) 5038,   -- 5035
      .prim "vnode_release(v)",   -- 5036
      .jmp 5038,   -- 5037
      .jmp 5039,   -- 5038
      .assign "h_" (.lit 0),   -- 5039
      .assign "h_" (.lit 0),   -- 5040
      .assign "h_" (.lit 0),   -- 5041
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 5042
      .jmp 5235,   -- 5043
      .choose "cok" (.lit 2),   -- 5044
      .br (.ne (.var "cok") (.lit 0)) 5065,   -- 5045
      .assign "op" (.lit 3),   -- 5046
      .br (.ne (.var "hv") (.lit 0)) 5060,   -- 5047
      .assign "v" (.var "hv"),   -- 5048
      .assign "hv" (.lit 0),   -- 5049
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5050
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5051
      .br (.ne (.var "sn") (.var "ov")) 5056,   -- 5052
      .assign "ov" (.var "sn"),   -- 5053
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5054
      .jmp 5052,   -- 5055
      .br (.eq (.var "ov") (.lit 1)) 5059,   -- 5056
      .prim "vnode_release(v)",   -- 5057
      .jmp 5059,   -- 5058
      .jmp 5060,   -- 5059
      .assign "h_" (.lit 0),   -- 5060
      .assign "h_" (.lit 0),   -- 5061
      .assign "h_" (.lit 0),   -- 5062
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 5063
      .jmp 5235,   -- 5064
      .choose "cok" (.lit 2),   -- 5065
      .br (.ne (.var "cok") (.lit 0)) 5086,   -- 5066
      .assign "op" (.lit 3),   -- 5067
      .br (.ne (.var "hv") (.lit 0)) 5081,   -- 5068
      .assign "v" (.var "hv"),   -- 5069
      .assign "hv" (.lit 0),   -- 5070
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5071
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5072
      .br (.ne (.var "sn") (.var "ov")) 5077,   -- 5073
      .assign "ov" (.var "sn"),   -- 5074
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5075
      .jmp 5073,   -- 5076
      .br (.eq (.var "ov") (.lit 1)) 5080,   -- 5077
      .prim "vnode_release(v)",   -- 5078
      .jmp 5080,   -- 5079
      .jmp 5081,   -- 5080
      .assign "h_" (.lit 0),   -- 5081
      .assign "h_" (.lit 0),   -- 5082
      .assign "h_" (.lit 0),   -- 5083
      .assign "cr" (.sym "ERR(EISDIR)" 18446744073709551595),   -- 5084
      .jmp 5235,   -- 5085
      .assign "cf" (.sym "NULL" 0),   -- 5086
      .assign "op" (.lit 4),   -- 5087
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 5134,   -- 5088
      .assign "v" (.var "hv"),   -- 5089
      .choose "nf" (.lit 4),   -- 5090
      .br (.ne (.var "nf") (.lit 0)) 5098,   -- 5091
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 5092
      .br (.eq (.var "ok") (.lit 0)) 5096,   -- 5093
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 5094
      .jmp 5097,   -- 5095
      .assign "nf" (.lit 0),   -- 5096
      .jmp 5098,   -- 5097
      .br (.eq (.var "nf") (.sym "NULL" 0)) 5101,   -- 5098
      .jmp 5130,   -- 5099
      .jmp 5101,   -- 5100
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 5101
      .xchg "_" (Ref.at "fv" (.var "nf")) (.var "v"),   -- 5102
      .choose "r" (.lit 2),   -- 5103
      .br (.ne (.var "r") (.lit 0)) 5130,   -- 5104
      .load "ov" (Ref.at "frefs" (.var "nf")),   -- 5105
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5106
      .br (.ne (.var "sn") (.var "ov")) 5111,   -- 5107
      .assign "ov" (.var "sn"),   -- 5108
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5109
      .jmp 5107,   -- 5110
      .br (.ne (.var "ov") (.lit 1)) 5114,   -- 5111
      .jmp 5128,   -- 5112
      .jmp 5114,   -- 5113
      .prim "file_release(nf)",   -- 5114
      .xchg "x" (Ref.at "fv" (.var "nf")) (.sym "NULL" 0),   -- 5115
      .br (.ne (.var "x") (.sym "NULL" 0)) 5127,   -- 5116
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 5117
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5118
      .br (.ne (.var "sn") (.var "ov")) 5123,   -- 5119
      .assign "ov" (.var "sn"),   -- 5120
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5121
      .jmp 5119,   -- 5122
      .br (.eq (.var "ov") (.lit 1)) 5126,   -- 5123
      .prim "vnode_release(x)",   -- 5124
      .jmp 5126,   -- 5125
      .jmp 5127,   -- 5126
      .xchg "_" (Ref.at "flive" (.var "nf")) (.lit 0),   -- 5127
      .jmp 5130,   -- 5128
      .jmp 5130,   -- 5129
      .br (.and (.ne (.var "nf") (.lit 0)) (.eq (.var "r") (.lit 0))) 5133,   -- 5130
      .assign "hf" (.var "nf"),   -- 5131
      .jmp 5133,   -- 5132
      .jmp 5134,   -- 5133
      .assign "h_" (.lit 0),   -- 5134
      .assign "h_" (.lit 0),   -- 5135
      .assign "h_" (.lit 0),   -- 5136
      .assign "cf" (.var "hf"),   -- 5137
      .assign "cr" (.mul (.sym "ERR(ENFILE)" 18446744073709551593) (.sub (.lit 1) (.var "hf"))),   -- 5138
      .assign "op" (.lit 3),   -- 5139
      .br (.ne (.var "hv") (.lit 0)) 5153,   -- 5140
      .assign "v" (.var "hv"),   -- 5141
      .assign "hv" (.lit 0),   -- 5142
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5143
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5144
      .br (.ne (.var "sn") (.var "ov")) 5149,   -- 5145
      .assign "ov" (.var "sn"),   -- 5146
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5147
      .jmp 5145,   -- 5148
      .br (.eq (.var "ov") (.lit 1)) 5152,   -- 5149
      .prim "vnode_release(v)",   -- 5150
      .jmp 5152,   -- 5151
      .jmp 5153,   -- 5152
      .assign "h_" (.lit 0),   -- 5153
      .assign "h_" (.lit 0),   -- 5154
      .assign "h_" (.lit 0),   -- 5155
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 5235,   -- 5156
      .choose "ci" (.lit 2),   -- 5157
      .br (.eq (.var "ci") (.lit 0)) 5200,   -- 5158
      .assign "op" (.lit 6),   -- 5159
      .br (.ne (.var "hf") (.lit 0)) 5165,   -- 5160
      .assign "f" (.var "hf"),   -- 5161
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 5162
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 5163
      .jmp 5165,   -- 5164
      .assign "h_" (.lit 0),   -- 5165
      .assign "h_" (.lit 0),   -- 5166
      .assign "h_" (.lit 0),   -- 5167
      .assign "op" (.lit 8),   -- 5168
      .br (.ne (.var "hf") (.lit 0)) 5196,   -- 5169
      .assign "f" (.var "hf"),   -- 5170
      .assign "hf" (.lit 0),   -- 5171
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 5172
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5173
      .br (.ne (.var "sn") (.var "ov")) 5178,   -- 5174
      .assign "ov" (.var "sn"),   -- 5175
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5176
      .jmp 5174,   -- 5177
      .br (.ne (.var "ov") (.lit 1)) 5181,   -- 5178
      .jmp 5195,   -- 5179
      .jmp 5181,   -- 5180
      .prim "file_release(f)",   -- 5181
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 5182
      .br (.ne (.var "x") (.sym "NULL" 0)) 5194,   -- 5183
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 5184
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5185
      .br (.ne (.var "sn") (.var "ov")) 5190,   -- 5186
      .assign "ov" (.var "sn"),   -- 5187
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5188
      .jmp 5186,   -- 5189
      .br (.eq (.var "ov") (.lit 1)) 5193,   -- 5190
      .prim "vnode_release(x)",   -- 5191
      .jmp 5193,   -- 5192
      .jmp 5194,   -- 5193
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 5194
      .jmp 5196,   -- 5195
      .assign "h_" (.lit 0),   -- 5196
      .assign "h_" (.lit 0),   -- 5197
      .assign "h_" (.lit 0),   -- 5198
      .jmp 5200,   -- 5199
      .assign "cr" (.mul (.var "ci") (.sym "ERR(EMFILE)" 18446744073709551592)),   -- 5200
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 5234,   -- 5201
      .assign "op" (.lit 8),   -- 5202
      .br (.ne (.var "hf") (.lit 0)) 5230,   -- 5203
      .assign "f" (.var "hf"),   -- 5204
      .assign "hf" (.lit 0),   -- 5205
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 5206
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5207
      .br (.ne (.var "sn") (.var "ov")) 5212,   -- 5208
      .assign "ov" (.var "sn"),   -- 5209
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5210
      .jmp 5208,   -- 5211
      .br (.ne (.var "ov") (.lit 1)) 5215,   -- 5212
      .jmp 5229,   -- 5213
      .jmp 5215,   -- 5214
      .prim "file_release(f)",   -- 5215
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 5216
      .br (.ne (.var "x") (.sym "NULL" 0)) 5228,   -- 5217
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 5218
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5219
      .br (.ne (.var "sn") (.var "ov")) 5224,   -- 5220
      .assign "ov" (.var "sn"),   -- 5221
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5222
      .jmp 5220,   -- 5223
      .br (.eq (.var "ov") (.lit 1)) 5227,   -- 5224
      .prim "vnode_release(x)",   -- 5225
      .jmp 5227,   -- 5226
      .jmp 5228,   -- 5227
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 5228
      .jmp 5230,   -- 5229
      .assign "h_" (.lit 0),   -- 5230
      .assign "h_" (.lit 0),   -- 5231
      .assign "h_" (.lit 0),   -- 5232
      .jmp 5234,   -- 5233
      .jmp 5235,   -- 5234
      .jmp 5242,   -- 5235
      .br (.eq (.var "cr") (.sym "ERR(ENOENT)" 18446744073709551614)) 5242,   -- 5236
      .choose "cok" (.lit 2),   -- 5237
      .br (.ne (.var "cok") (.lit 0)) 5241,   -- 5238
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 5239
      .jmp 5241,   -- 5240
      .jmp 5242,   -- 5241
      .jmp 5461,   -- 5242
      .store (Ref.scalar "len") (.lit 0),   -- 5243
      .choose "fs" (.lit 2),   -- 5244
      .br (.eq (.var "fs") (.sym "NULL" 0)) 5248,   -- 5245
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 5246
      .jmp 5461,   -- 5247
      .assign "lim" (.sym "SCRATCH_LEN" 512),   -- 5248
      .br (.lt (.var "lim") (.var "n")) 5252,   -- 5249
      .assign "k" (.var "lim"),   -- 5250
      .jmp 5253,   -- 5251
      .assign "k" (.var "n"),   -- 5252
      .assign "n" (.var "k"),   -- 5253
      .assign "op" (.lit 2),   -- 5254
      .br (.eq (.var "hv") (.lit 0)) 5266,   -- 5255
      .choose "mv" (.lit 3),   -- 5256
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 5257
      .load "e" (Ref.at "ext" (.var "mv")),   -- 5258
      .br (.ne (.var "e") (.lit 0)) 5265,   -- 5259
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 5260
      .br (.eq (.var "ok") (.var "e")) 5264,   -- 5261
      .assign "hv" (.var "mv"),   -- 5262
      .jmp 5264,   -- 5263
      .jmp 5265,   -- 5264
      .jmp 5266,   -- 5265
      .assign "h_" (.lit 0),   -- 5266
      .assign "h_" (.lit 0),   -- 5267
      .assign "h_" (.lit 0),   -- 5268
      .assign "op" (.lit 1),   -- 5269
      .br (.ne (.var "hv") (.lit 0)) 5275,   -- 5270
      .assign "v" (.var "hv"),   -- 5271
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 5272
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 5273
      .jmp 5275,   -- 5274
      .assign "h_" (.lit 0),   -- 5275
      .assign "h_" (.lit 0),   -- 5276
      .assign "h_" (.lit 0),   -- 5277
      .assign "cwd" (.var "hv"),   -- 5278
      .assign "op" (.lit 14),   -- 5279
      .br (.ne (.var "hv") (.lit 0)) 5436,   -- 5280
      .assign "v" (.var "hv"),   -- 5281
      .choose "root" (.lit 4),   -- 5282
      .br (.ne (.var "root") (.lit 0)) 5286,   -- 5283
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 5284
      .jmp 5286,   -- 5285
      .br (.ne (.var "root") (.sym "NULL" 0)) 5434,   -- 5286
      .assign "cur" (.var "v"),   -- 5287
      .fetchAdd "_" (Ref.at "vcnt" (.var "cur")) (.lit 1),   -- 5288
      .assign "r" (.lit 0),   -- 5289
      .br (.ne (.var "cur") (.var "root")) 5415,   -- 5290
      .assign "dir" (.var "cur"),   -- 5291
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 5292
      .choose "sk" (.lit 4),   -- 5293
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 5307,   -- 5294
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 5295
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5296
      .br (.ne (.var "sn") (.var "ov")) 5301,   -- 5297
      .assign "ov" (.var "sn"),   -- 5298
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5299
      .jmp 5297,   -- 5300
      .br (.eq (.var "ov") (.lit 1)) 5304,   -- 5301
      .prim "vnode_release(dir)",   -- 5302
      .jmp 5304,   -- 5303
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 5304
      .jmp 5374,   -- 5305
      .jmp 5307,   -- 5306
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 5312,   -- 5307
      .assign "w" (.var "dir"),   -- 5308
      .assign "r" (.lit 0),   -- 5309
      .jmp 5374,   -- 5310
      .jmp 5312,   -- 5311
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 5336,   -- 5312
      .choose "m" (.lit 3),   -- 5313
      .br (.ne (.var "m") (.sym "NULL" 0)) 5335,   -- 5314
      .load "x" (Ref.at "mcov" (.var "m")),   -- 5315
      .br (.ne (.var "x") (.sym "NULL" 0)) 5319,   -- 5316
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5317
      .jmp 5319,   -- 5318
      .assign "c" (.var "x"),   -- 5319
      .br (.ne (.var "c") (.sym "NULL" 0)) 5333,   -- 5320
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 5321
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5322
      .br (.ne (.var "sn") (.var "ov")) 5327,   -- 5323
      .assign "ov" (.var "sn"),   -- 5324
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5325
      .jmp 5323,   -- 5326
      .br (.eq (.var "ov") (.lit 1)) 5330,   -- 5327
      .prim "vnode_release(dir)",   -- 5328
      .jmp 5330,   -- 5329
      .assign "dir" (.var "c"),   -- 5330
      .choose "m" (.lit 3),   -- 5331
      .jmp 5334,   -- 5332
      .assign "m" (.sym "NULL" 0),   -- 5333
      .jmp 5314,   -- 5334
      .jmp 5336,   -- 5335
      .choose "w" (.lit 4),   -- 5336
      .br (.ne (.var "w") (.lit 0)) 5341,   -- 5337
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 5338
      .assign "r" (.lit 0),   -- 5339
      .jmp 5342,   -- 5340
      .assign "r" (.lit 1),   -- 5341
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 5342
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5343
      .br (.ne (.var "sn") (.var "ov")) 5348,   -- 5344
      .assign "ov" (.var "sn"),   -- 5345
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5346
      .jmp 5344,   -- 5347
      .br (.eq (.var "ov") (.lit 1)) 5351,   -- 5348
      .prim "vnode_release(dir)",   -- 5349
      .jmp 5351,   -- 5350
      .br (.ne (.var "r") (.lit 0)) 5354,   -- 5351
      .jmp 5374,   -- 5352
      .jmp 5354,   -- 5353
      .choose "m" (.lit 3),   -- 5354
      .br (.ne (.var "m") (.sym "NULL" 0)) 5374,   -- 5355
      .load "x" (Ref.at "mroot" (.var "m")),   -- 5356
      .br (.ne (.var "x") (.sym "NULL" 0)) 5360,   -- 5357
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5358
      .jmp 5360,   -- 5359
      .assign "c" (.var "x"),   -- 5360
      .br (.ne (.var "c") (.sym "NULL" 0)) 5373,   -- 5361
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 5362
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5363
      .br (.ne (.var "sn") (.var "ov")) 5368,   -- 5364
      .assign "ov" (.var "sn"),   -- 5365
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5366
      .jmp 5364,   -- 5367
      .br (.eq (.var "ov") (.lit 1)) 5371,   -- 5368
      .prim "vnode_release(w)",   -- 5369
      .jmp 5371,   -- 5370
      .assign "w" (.var "c"),   -- 5371
      .jmp 5373,   -- 5372
      .jmp 5374,   -- 5373
      .br (.ne (.var "r") (.lit 0)) 5377,   -- 5374
      .jmp 5415,   -- 5375
      .jmp 5377,   -- 5376
      .choose "r" (.lit 2),   -- 5377
      .br (.ne (.var "r") (.lit 0)) 5390,   -- 5378
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 5379
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5380
      .br (.ne (.var "sn") (.var "ov")) 5385,   -- 5381
      .assign "ov" (.var "sn"),   -- 5382
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5383
      .jmp 5381,   -- 5384
      .br (.eq (.var "ov") (.lit 1)) 5388,   -- 5385
      .prim "vnode_release(w)",   -- 5386
      .jmp 5388,   -- 5387
      .jmp 5415,   -- 5388
      .jmp 5390,   -- 5389
      .choose "nd" (.lit 2),   -- 5390
      .br (.ne (.var "nd") (.lit 0)) 5404,   -- 5391
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 5392
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5393
      .br (.ne (.var "sn") (.var "ov")) 5398,   -- 5394
      .assign "ov" (.var "sn"),   -- 5395
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5396
      .jmp 5394,   -- 5397
      .br (.eq (.var "ov") (.lit 1)) 5401,   -- 5398
      .prim "vnode_release(w)",   -- 5399
      .jmp 5401,   -- 5400
      .assign "r" (.sym "ERR(ERANGE)" 1),   -- 5401
      .jmp 5415,   -- 5402
      .jmp 5404,   -- 5403
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5404
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5405
      .br (.ne (.var "sn") (.var "ov")) 5410,   -- 5406
      .assign "ov" (.var "sn"),   -- 5407
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5408
      .jmp 5406,   -- 5409
      .br (.eq (.var "ov") (.lit 1)) 5413,   -- 5410
      .prim "vnode_release(cur)",   -- 5411
      .jmp 5413,   -- 5412
      .assign "cur" (.var "w"),   -- 5413
      .jmp 5290,   -- 5414
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5415
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5416
      .br (.ne (.var "sn") (.var "ov")) 5421,   -- 5417
      .assign "ov" (.var "sn"),   -- 5418
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5419
      .jmp 5417,   -- 5420
      .br (.eq (.var "ov") (.lit 1)) 5424,   -- 5421
      .prim "vnode_release(cur)",   -- 5422
      .jmp 5424,   -- 5423
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 5424
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5425
      .br (.ne (.var "sn") (.var "ov")) 5430,   -- 5426
      .assign "ov" (.var "sn"),   -- 5427
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5428
      .jmp 5426,   -- 5429
      .br (.eq (.var "ov") (.lit 1)) 5433,   -- 5430
      .prim "vnode_release(root)",   -- 5431
      .jmp 5433,   -- 5432
      .jmp 5435,   -- 5433
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 5434
      .jmp 5436,   -- 5435
      .assign "h_" (.lit 0),   -- 5436
      .assign "h_" (.lit 0),   -- 5437
      .choose "cp" (.lit 18446744073709551616),   -- 5438
      .assign "cr" (.var "cp"),   -- 5439
      .assign "op" (.lit 3),   -- 5440
      .br (.ne (.var "hv") (.lit 0)) 5454,   -- 5441
      .assign "v" (.var "hv"),   -- 5442
      .assign "hv" (.lit 0),   -- 5443
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5444
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5445
      .br (.ne (.var "sn") (.var "ov")) 5450,   -- 5446
      .assign "ov" (.var "sn"),   -- 5447
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5448
      .jmp 5446,   -- 5449
      .br (.eq (.var "ov") (.lit 1)) 5453,   -- 5450
      .prim "vnode_release(v)",   -- 5451
      .jmp 5453,   -- 5452
      .jmp 5454,   -- 5453
      .assign "h_" (.lit 0),   -- 5454
      .assign "h_" (.lit 0),   -- 5455
      .assign "h_" (.lit 0),   -- 5456
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 5461,   -- 5457
      .store (Ref.scalar "len") (.var "cr"),   -- 5458
      .assign "cr" (.lit 0),   -- 5459
      .jmp 5461,   -- 5460
      .jmp 5462,   -- 5461
      .choose "again" (.lit 2),   -- 5462
      .jmp 2,   -- 5463
      .choose "op" (.lit 15),   -- 5464
      .br (.eq (.var "op") (.lit 0)) 5475,   -- 5465
      .br (.eq (.var "hv") (.lit 0)) 5474,   -- 5466
      .choose "mv" (.lit 3),   -- 5467
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 5468
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 5469
      .br (.eq (.var "ok") (.lit 0)) 5473,   -- 5470
      .assign "hv" (.var "mv"),   -- 5471
      .jmp 5473,   -- 5472
      .jmp 5474,   -- 5473
      .jmp 6160,   -- 5474
      .br (.eq (.var "op") (.lit 1)) 5482,   -- 5475
      .br (.ne (.var "hv") (.lit 0)) 5481,   -- 5476
      .assign "v" (.var "hv"),   -- 5477
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 5478
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 5479
      .jmp 5481,   -- 5480
      .jmp 6160,   -- 5481
      .br (.eq (.var "op") (.lit 2)) 5495,   -- 5482
      .br (.eq (.var "hv") (.lit 0)) 5494,   -- 5483
      .choose "mv" (.lit 3),   -- 5484
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 5485
      .load "e" (Ref.at "ext" (.var "mv")),   -- 5486
      .br (.ne (.var "e") (.lit 0)) 5493,   -- 5487
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 5488
      .br (.eq (.var "ok") (.var "e")) 5492,   -- 5489
      .assign "hv" (.var "mv"),   -- 5490
      .jmp 5492,   -- 5491
      .jmp 5493,   -- 5492
      .jmp 5494,   -- 5493
      .jmp 6160,   -- 5494
      .br (.eq (.var "op") (.lit 3)) 5510,   -- 5495
      .br (.ne (.var "hv") (.lit 0)) 5509,   -- 5496
      .assign "v" (.var "hv"),   -- 5497
      .assign "hv" (.lit 0),   -- 5498
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5499
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5500
      .br (.ne (.var "sn") (.var "ov")) 5505,   -- 5501
      .assign "ov" (.var "sn"),   -- 5502
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5503
      .jmp 5501,   -- 5504
      .br (.eq (.var "ov") (.lit 1)) 5508,   -- 5505
      .prim "vnode_release(v)",   -- 5506
      .jmp 5508,   -- 5507
      .jmp 5509,   -- 5508
      .jmp 6160,   -- 5509
      .br (.eq (.var "op") (.lit 4)) 5558,   -- 5510
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 5557,   -- 5511
      .assign "v" (.var "hv"),   -- 5512
      .choose "nf" (.lit 4),   -- 5513
      .br (.ne (.var "nf") (.lit 0)) 5521,   -- 5514
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 5515
      .br (.eq (.var "ok") (.lit 0)) 5519,   -- 5516
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 5517
      .jmp 5520,   -- 5518
      .assign "nf" (.lit 0),   -- 5519
      .jmp 5521,   -- 5520
      .br (.eq (.var "nf") (.sym "NULL" 0)) 5524,   -- 5521
      .jmp 5553,   -- 5522
      .jmp 5524,   -- 5523
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 5524
      .xchg "_" (Ref.at "fv" (.var "nf")) (.var "v"),   -- 5525
      .choose "r" (.lit 2),   -- 5526
      .br (.ne (.var "r") (.lit 0)) 5553,   -- 5527
      .load "ov" (Ref.at "frefs" (.var "nf")),   -- 5528
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5529
      .br (.ne (.var "sn") (.var "ov")) 5534,   -- 5530
      .assign "ov" (.var "sn"),   -- 5531
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5532
      .jmp 5530,   -- 5533
      .br (.ne (.var "ov") (.lit 1)) 5537,   -- 5534
      .jmp 5551,   -- 5535
      .jmp 5537,   -- 5536
      .prim "file_release(nf)",   -- 5537
      .xchg "x" (Ref.at "fv" (.var "nf")) (.sym "NULL" 0),   -- 5538
      .br (.ne (.var "x") (.sym "NULL" 0)) 5550,   -- 5539
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 5540
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5541
      .br (.ne (.var "sn") (.var "ov")) 5546,   -- 5542
      .assign "ov" (.var "sn"),   -- 5543
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5544
      .jmp 5542,   -- 5545
      .br (.eq (.var "ov") (.lit 1)) 5549,   -- 5546
      .prim "vnode_release(x)",   -- 5547
      .jmp 5549,   -- 5548
      .jmp 5550,   -- 5549
      .xchg "_" (Ref.at "flive" (.var "nf")) (.lit 0),   -- 5550
      .jmp 5553,   -- 5551
      .jmp 5553,   -- 5552
      .br (.and (.ne (.var "nf") (.lit 0)) (.eq (.var "r") (.lit 0))) 5556,   -- 5553
      .assign "hf" (.var "nf"),   -- 5554
      .jmp 5556,   -- 5555
      .jmp 5557,   -- 5556
      .jmp 6160,   -- 5557
      .br (.eq (.var "op") (.lit 5)) 5571,   -- 5558
      .br (.eq (.var "hf") (.lit 0)) 5570,   -- 5559
      .choose "nf" (.lit 4),   -- 5560
      .br (.ne (.var "nf") (.lit 0)) 5568,   -- 5561
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 5562
      .br (.eq (.var "ok") (.lit 0)) 5566,   -- 5563
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 5564
      .jmp 5567,   -- 5565
      .assign "nf" (.lit 0),   -- 5566
      .jmp 5568,   -- 5567
      .assign "hf" (.var "nf"),   -- 5568
      .jmp 5570,   -- 5569
      .jmp 6160,   -- 5570
      .br (.eq (.var "op") (.lit 6)) 5578,   -- 5571
      .br (.ne (.var "hf") (.lit 0)) 5577,   -- 5572
      .assign "f" (.var "hf"),   -- 5573
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 5574
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 5575
      .jmp 5577,   -- 5576
      .jmp 6160,   -- 5577
      .br (.eq (.var "op") (.lit 7)) 5591,   -- 5578
      .br (.eq (.var "hf") (.lit 0)) 5590,   -- 5579
      .choose "mf" (.lit 3),   -- 5580
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 5581
      .load "e" (Ref.at "fext" (.var "mf")),   -- 5582
      .br (.ne (.var "e") (.lit 0)) 5589,   -- 5583
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 5584
      .br (.eq (.var "ok") (.var "e")) 5588,   -- 5585
      .assign "hf" (.var "mf"),   -- 5586
      .jmp 5588,   -- 5587
      .jmp 5589,   -- 5588
      .jmp 5590,   -- 5589
      .jmp 6160,   -- 5590
      .br (.eq (.var "op") (.lit 8)) 5620,   -- 5591
      .br (.ne (.var "hf") (.lit 0)) 5619,   -- 5592
      .assign "f" (.var "hf"),   -- 5593
      .assign "hf" (.lit 0),   -- 5594
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 5595
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5596
      .br (.ne (.var "sn") (.var "ov")) 5601,   -- 5597
      .assign "ov" (.var "sn"),   -- 5598
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5599
      .jmp 5597,   -- 5600
      .br (.ne (.var "ov") (.lit 1)) 5604,   -- 5601
      .jmp 5618,   -- 5602
      .jmp 5604,   -- 5603
      .prim "file_release(f)",   -- 5604
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 5605
      .br (.ne (.var "x") (.sym "NULL" 0)) 5617,   -- 5606
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 5607
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5608
      .br (.ne (.var "sn") (.var "ov")) 5613,   -- 5609
      .assign "ov" (.var "sn"),   -- 5610
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5611
      .jmp 5609,   -- 5612
      .br (.eq (.var "ov") (.lit 1)) 5616,   -- 5613
      .prim "vnode_release(x)",   -- 5614
      .jmp 5616,   -- 5615
      .jmp 5617,   -- 5616
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 5617
      .jmp 5619,   -- 5618
      .jmp 6160,   -- 5619
      .br (.eq (.var "op") (.lit 9)) 5630,   -- 5620
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 5629,   -- 5621
      .assign "f" (.var "hf"),   -- 5622
      .load "x" (Ref.at "fv" (.var "f")),   -- 5623
      .br (.ne (.var "x") (.sym "NULL" 0)) 5627,   -- 5624
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5625
      .jmp 5627,   -- 5626
      .assign "hv" (.var "x"),   -- 5627
      .jmp 5629,   -- 5628
      .jmp 6160,   -- 5629
      .br (.eq (.var "op") (.lit 10)) 5675,   -- 5630
      .assign "at" (.var "hv"),   -- 5631
      .choose "nm" (.lit 3),   -- 5632
      .br (.ne (.var "nm") (.lit 0)) 5639,   -- 5633
      .cas "ok" (Ref.at "mlive" (.var "nm")) (.lit 0) (.lit 1),   -- 5634
      .br (.ne (.var "ok") (.lit 0)) 5638,   -- 5635
      .assign "nm" (.lit 0),   -- 5636
      .jmp 5638,   -- 5637
      .jmp 5639,   -- 5638
      .br (.eq (.var "nm") (.sym "NULL" 0)) 5642,   -- 5639
      .jmp 5674,   -- 5640
      .jmp 5642,   -- 5641
      .br (.ne (.var "at") (.sym "NULL" 0)) 5645,   -- 5642
      .fetchAdd "_" (Ref.at "vcnt" (.var "at")) (.lit 1),   -- 5643
      .jmp 5645,   -- 5644
      .choose "root" (.lit 4),   -- 5645
      .br (.ne (.var "root") (.lit 0)) 5652,   -- 5646
      .cas "ok" (Ref.at "vcnt" (.var "root")) (.lit 0) (.lit 1),   -- 5647
      .br (.ne (.var "ok") (.lit 0)) 5651,   -- 5648
      .assign "root" (.lit 0),   -- 5649
      .jmp 5651,   -- 5650
      .jmp 5652,   -- 5651
      .br (.eq (.var "root") (.lit 0)) 5655,   -- 5652
      .assign "r" (.lit 1),   -- 5653
      .jmp 5656,   -- 5654
      .assign "r" (.lit 0),   -- 5655
      .br (.ne (.var "r") (.lit 0)) 5672,   -- 5656
      .br (.ne (.var "at") (.sym "NULL" 0)) 5668,   -- 5657
      .load "ov" (Ref.at "vcnt" (.var "at")),   -- 5658
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5659
      .br (.ne (.var "sn") (.var "ov")) 5664,   -- 5660
      .assign "ov" (.var "sn"),   -- 5661
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5662
      .jmp 5660,   -- 5663
      .br (.eq (.var "ov") (.lit 1)) 5667,   -- 5664
      .prim "vnode_release(at)",   -- 5665
      .jmp 5667,   -- 5666
      .jmp 5668,   -- 5667
      .xchg "_" (Ref.at "mlive" (.var "nm")) (.lit 0),   -- 5668
      .assign "nm" (.sym "NULL" 0),   -- 5669
      .jmp 5674,   -- 5670
      .jmp 5672,   -- 5671
      .xchg "_" (Ref.at "mcov" (.var "nm")) (.var "at"),   -- 5672
      .xchg "_" (Ref.at "mroot" (.var "nm")) (.var "root"),   -- 5673
      .jmp 6160,   -- 5674
      .br (.eq (.var "op") (.lit 11)) 5685,   -- 5675
      .br (.eq (.var "hv") (.lit 0)) 5684,   -- 5676
      .choose "m" (.lit 3),   -- 5677
      .load "x" (Ref.at "mroot" (.var "m")),   -- 5678
      .br (.ne (.var "x") (.sym "NULL" 0)) 5682,   -- 5679
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5680
      .jmp 5682,   -- 5681
      .assign "hv" (.var "x"),   -- 5682
      .jmp 5684,   -- 5683
      .jmp 6160,   -- 5684
      .br (.eq (.var "op") (.lit 12)) 5695,   -- 5685
      .br (.eq (.var "hv") (.lit 0)) 5694,   -- 5686
      .choose "m" (.lit 3),   -- 5687
      .load "x" (Ref.at "mcov" (.var "m")),   -- 5688
      .br (.ne (.var "x") (.sym "NULL" 0)) 5692,   -- 5689
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5690
      .jmp 5692,   -- 5691
      .assign "hv" (.var "x"),   -- 5692
      .jmp 5694,   -- 5693
      .jmp 6160,   -- 5694
      .br (.eq (.var "op") (.lit 13)) 6004,   -- 5695
      .assign "ls" (.var "hv"),   -- 5696
      .choose "lk" (.lit 2),   -- 5697
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 5713,   -- 5698
      .choose "root" (.lit 4),   -- 5699
      .br (.ne (.var "root") (.lit 0)) 5703,   -- 5700
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 5701
      .jmp 5703,   -- 5702
      .br (.ne (.var "root") (.sym "NULL" 0)) 5712,   -- 5703
      .br (.ne (.var "ls") (.sym "NULL" 0)) 5708,   -- 5704
      .assign "start" (.var "ls"),   -- 5705
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 5706
      .jmp 5711,   -- 5707
      .choose "start" (.lit 3),   -- 5708
      .assign "start" (.add (.var "start") (.lit 1)),   -- 5709
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 5710
      .jmp 5712,   -- 5711
      .jmp 5723,   -- 5712
      .choose "m" (.lit 3),   -- 5713
      .load "x" (Ref.at "mroot" (.var "m")),   -- 5714
      .br (.ne (.var "x") (.sym "NULL" 0)) 5718,   -- 5715
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5716
      .jmp 5718,   -- 5717
      .assign "root" (.var "x"),   -- 5718
      .br (.ne (.var "root") (.sym "NULL" 0)) 5723,   -- 5719
      .assign "start" (.var "root"),   -- 5720
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 5721
      .jmp 5723,   -- 5722
      .br (.ne (.var "root") (.sym "NULL" 0)) 5986,   -- 5723
      .assign "stk" (.lit 0),   -- 5724
      .assign "cur" (.var "start"),   -- 5725
      .assign "nl" (.lit 0),   -- 5726
      .choose "wk" (.lit 2),   -- 5727
      .br (.ne (.var "wk") (.lit 0)) 5741,   -- 5728
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5729
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5730
      .br (.ne (.var "sn") (.var "ov")) 5735,   -- 5731
      .assign "ov" (.var "sn"),   -- 5732
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5733
      .jmp 5731,   -- 5734
      .br (.eq (.var "ov") (.lit 1)) 5738,   -- 5735
      .prim "vnode_release(cur)",   -- 5736
      .jmp 5738,   -- 5737
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 5738
      .assign "cur" (.var "root"),   -- 5739
      .jmp 5741,   -- 5740
      .br .tt 5955,   -- 5741
      .choose "wk" (.lit 5),   -- 5742
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 5780,   -- 5743
      .choose "lnk" (.lit 4),   -- 5744
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 5745
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 5750,   -- 5746
      .choose "lnk" (.lit 4),   -- 5747
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 5748
      .jmp 5746,   -- 5749
      .assign "stk" (.var "sq"),   -- 5750
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 5770,   -- 5751
      .choose "nd" (.lit 2),   -- 5752
      .br (.ne (.var "nd") (.lit 0)) 5766,   -- 5753
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5754
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5755
      .br (.ne (.var "sn") (.var "ov")) 5760,   -- 5756
      .assign "ov" (.var "sn"),   -- 5757
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5758
      .jmp 5756,   -- 5759
      .br (.eq (.var "ov") (.lit 1)) 5763,   -- 5760
      .prim "vnode_release(cur)",   -- 5761
      .jmp 5763,   -- 5762
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 5763
      .jmp 5955,   -- 5764
      .jmp 5769,   -- 5765
      .assign "w" (.var "cur"),   -- 5766
      .assign "r" (.lit 0),   -- 5767
      .jmp 5955,   -- 5768
      .jmp 5779,   -- 5769
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 5770
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5771
      .br (.ne (.var "sn") (.var "ov")) 5776,   -- 5772
      .assign "ov" (.var "sn"),   -- 5773
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5774
      .jmp 5772,   -- 5775
      .br (.eq (.var "ov") (.lit 1)) 5779,   -- 5776
      .prim "vnode_release(lnk)",   -- 5777
      .jmp 5779,   -- 5778
      .jmp 5954,   -- 5779
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 5793,   -- 5780
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5781
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5782
      .br (.ne (.var "sn") (.var "ov")) 5787,   -- 5783
      .assign "ov" (.var "sn"),   -- 5784
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5785
      .jmp 5783,   -- 5786
      .br (.eq (.var "ov") (.lit 1)) 5790,   -- 5787
      .prim "vnode_release(cur)",   -- 5788
      .jmp 5790,   -- 5789
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 5790
      .jmp 5955,   -- 5791
      .jmp 5793,   -- 5792
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 5806,   -- 5793
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5794
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5795
      .br (.ne (.var "sn") (.var "ov")) 5800,   -- 5796
      .assign "ov" (.var "sn"),   -- 5797
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5798
      .jmp 5796,   -- 5799
      .br (.eq (.var "ov") (.lit 1)) 5803,   -- 5800
      .prim "vnode_release(cur)",   -- 5801
      .jmp 5803,   -- 5802
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 5803
      .jmp 5955,   -- 5804
      .jmp 5806,   -- 5805
      .assign "dir" (.var "cur"),   -- 5806
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 5807
      .choose "sk" (.lit 4),   -- 5808
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 5822,   -- 5809
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 5810
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5811
      .br (.ne (.var "sn") (.var "ov")) 5816,   -- 5812
      .assign "ov" (.var "sn"),   -- 5813
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5814
      .jmp 5812,   -- 5815
      .br (.eq (.var "ov") (.lit 1)) 5819,   -- 5816
      .prim "vnode_release(dir)",   -- 5817
      .jmp 5819,   -- 5818
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 5819
      .jmp 5889,   -- 5820
      .jmp 5822,   -- 5821
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 5827,   -- 5822
      .assign "w" (.var "dir"),   -- 5823
      .assign "r" (.lit 0),   -- 5824
      .jmp 5889,   -- 5825
      .jmp 5827,   -- 5826
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 5851,   -- 5827
      .choose "m" (.lit 3),   -- 5828
      .br (.ne (.var "m") (.sym "NULL" 0)) 5850,   -- 5829
      .load "x" (Ref.at "mcov" (.var "m")),   -- 5830
      .br (.ne (.var "x") (.sym "NULL" 0)) 5834,   -- 5831
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5832
      .jmp 5834,   -- 5833
      .assign "c" (.var "x"),   -- 5834
      .br (.ne (.var "c") (.sym "NULL" 0)) 5848,   -- 5835
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 5836
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5837
      .br (.ne (.var "sn") (.var "ov")) 5842,   -- 5838
      .assign "ov" (.var "sn"),   -- 5839
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5840
      .jmp 5838,   -- 5841
      .br (.eq (.var "ov") (.lit 1)) 5845,   -- 5842
      .prim "vnode_release(dir)",   -- 5843
      .jmp 5845,   -- 5844
      .assign "dir" (.var "c"),   -- 5845
      .choose "m" (.lit 3),   -- 5846
      .jmp 5849,   -- 5847
      .assign "m" (.sym "NULL" 0),   -- 5848
      .jmp 5829,   -- 5849
      .jmp 5851,   -- 5850
      .choose "w" (.lit 4),   -- 5851
      .br (.ne (.var "w") (.lit 0)) 5856,   -- 5852
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 5853
      .assign "r" (.lit 0),   -- 5854
      .jmp 5857,   -- 5855
      .assign "r" (.lit 1),   -- 5856
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 5857
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5858
      .br (.ne (.var "sn") (.var "ov")) 5863,   -- 5859
      .assign "ov" (.var "sn"),   -- 5860
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5861
      .jmp 5859,   -- 5862
      .br (.eq (.var "ov") (.lit 1)) 5866,   -- 5863
      .prim "vnode_release(dir)",   -- 5864
      .jmp 5866,   -- 5865
      .br (.ne (.var "r") (.lit 0)) 5869,   -- 5866
      .jmp 5889,   -- 5867
      .jmp 5869,   -- 5868
      .choose "m" (.lit 3),   -- 5869
      .br (.ne (.var "m") (.sym "NULL" 0)) 5889,   -- 5870
      .load "x" (Ref.at "mroot" (.var "m")),   -- 5871
      .br (.ne (.var "x") (.sym "NULL" 0)) 5875,   -- 5872
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 5873
      .jmp 5875,   -- 5874
      .assign "c" (.var "x"),   -- 5875
      .br (.ne (.var "c") (.sym "NULL" 0)) 5888,   -- 5876
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 5877
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5878
      .br (.ne (.var "sn") (.var "ov")) 5883,   -- 5879
      .assign "ov" (.var "sn"),   -- 5880
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5881
      .jmp 5879,   -- 5882
      .br (.eq (.var "ov") (.lit 1)) 5886,   -- 5883
      .prim "vnode_release(w)",   -- 5884
      .jmp 5886,   -- 5885
      .assign "w" (.var "c"),   -- 5886
      .jmp 5888,   -- 5887
      .jmp 5889,   -- 5888
      .br (.ne (.var "r") (.lit 0)) 5901,   -- 5889
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5890
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5891
      .br (.ne (.var "sn") (.var "ov")) 5896,   -- 5892
      .assign "ov" (.var "sn"),   -- 5893
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5894
      .jmp 5892,   -- 5895
      .br (.eq (.var "ov") (.lit 1)) 5899,   -- 5896
      .prim "vnode_release(cur)",   -- 5897
      .jmp 5899,   -- 5898
      .jmp 5955,   -- 5899
      .jmp 5901,   -- 5900
      .choose "fol" (.lit 2),   -- 5901
      .br (.ne (.var "fol") (.lit 0)) 5944,   -- 5902
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 5903
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 5926,   -- 5904
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 5905
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5906
      .br (.ne (.var "sn") (.var "ov")) 5911,   -- 5907
      .assign "ov" (.var "sn"),   -- 5908
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5909
      .jmp 5907,   -- 5910
      .br (.eq (.var "ov") (.lit 1)) 5914,   -- 5911
      .prim "vnode_release(w)",   -- 5912
      .jmp 5914,   -- 5913
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5914
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5915
      .br (.ne (.var "sn") (.var "ov")) 5920,   -- 5916
      .assign "ov" (.var "sn"),   -- 5917
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5918
      .jmp 5916,   -- 5919
      .br (.eq (.var "ov") (.lit 1)) 5923,   -- 5920
      .prim "vnode_release(cur)",   -- 5921
      .jmp 5923,   -- 5922
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 5923
      .jmp 5955,   -- 5924
      .jmp 5926,   -- 5925
      .br (.lt (.lit 3) (.var "w")) 5928,   -- 5926
      .jmp 5926,   -- 5927
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 5928
      .choose "wk" (.lit 2),   -- 5929
      .br (.ne (.var "wk") (.lit 0)) 5943,   -- 5930
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5931
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5932
      .br (.ne (.var "sn") (.var "ov")) 5937,   -- 5933
      .assign "ov" (.var "sn"),   -- 5934
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5935
      .jmp 5933,   -- 5936
      .br (.eq (.var "ov") (.lit 1)) 5940,   -- 5937
      .prim "vnode_release(cur)",   -- 5938
      .jmp 5940,   -- 5939
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 5940
      .assign "cur" (.var "root"),   -- 5941
      .jmp 5943,   -- 5942
      .jmp 5954,   -- 5943
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 5944
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5945
      .br (.ne (.var "sn") (.var "ov")) 5950,   -- 5946
      .assign "ov" (.var "sn"),   -- 5947
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5948
      .jmp 5946,   -- 5949
      .br (.eq (.var "ov") (.lit 1)) 5953,   -- 5950
      .prim "vnode_release(cur)",   -- 5951
      .jmp 5953,   -- 5952
      .assign "cur" (.var "w"),   -- 5953
      .jmp 5741,   -- 5954
      .br .tt 5976,   -- 5955
      .choose "lnk" (.lit 4),   -- 5956
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 5957
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 5962,   -- 5958
      .choose "lnk" (.lit 4),   -- 5959
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 5960
      .jmp 5958,   -- 5961
      .assign "stk" (.var "sq"),   -- 5962
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 5966,   -- 5963
      .jmp 5976,   -- 5964
      .jmp 5966,   -- 5965
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 5966
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5967
      .br (.ne (.var "sn") (.var "ov")) 5972,   -- 5968
      .assign "ov" (.var "sn"),   -- 5969
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5970
      .jmp 5968,   -- 5971
      .br (.eq (.var "ov") (.lit 1)) 5975,   -- 5972
      .prim "vnode_release(lnk)",   -- 5973
      .jmp 5975,   -- 5974
      .jmp 5955,   -- 5975
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 5976
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5977
      .br (.ne (.var "sn") (.var "ov")) 5982,   -- 5978
      .assign "ov" (.var "sn"),   -- 5979
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5980
      .jmp 5978,   -- 5981
      .br (.eq (.var "ov") (.lit 1)) 5985,   -- 5982
      .prim "vnode_release(root)",   -- 5983
      .jmp 5985,   -- 5984
      .jmp 5987,   -- 5985
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 5986
      .br (.ne (.var "ls") (.sym "NULL" 0)) 6000,   -- 5987
      .assign "v" (.var "hv"),   -- 5988
      .assign "hv" (.lit 0),   -- 5989
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 5990
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5991
      .br (.ne (.var "sn") (.var "ov")) 5996,   -- 5992
      .assign "ov" (.var "sn"),   -- 5993
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 5994
      .jmp 5992,   -- 5995
      .br (.eq (.var "ov") (.lit 1)) 5999,   -- 5996
      .prim "vnode_release(v)",   -- 5997
      .jmp 5999,   -- 5998
      .jmp 6000,   -- 5999
      .br (.eq (.var "r") (.lit 0)) 6003,   -- 6000
      .assign "hv" (.var "w"),   -- 6001
      .jmp 6003,   -- 6002
      .jmp 6160,   -- 6003
      .br (.ne (.var "hv") (.lit 0)) 6160,   -- 6004
      .assign "v" (.var "hv"),   -- 6005
      .choose "root" (.lit 4),   -- 6006
      .br (.ne (.var "root") (.lit 0)) 6010,   -- 6007
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 6008
      .jmp 6010,   -- 6009
      .br (.ne (.var "root") (.sym "NULL" 0)) 6158,   -- 6010
      .assign "cur" (.var "v"),   -- 6011
      .fetchAdd "_" (Ref.at "vcnt" (.var "cur")) (.lit 1),   -- 6012
      .assign "r" (.lit 0),   -- 6013
      .br (.ne (.var "cur") (.var "root")) 6139,   -- 6014
      .assign "dir" (.var "cur"),   -- 6015
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 6016
      .choose "sk" (.lit 4),   -- 6017
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 6031,   -- 6018
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 6019
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6020
      .br (.ne (.var "sn") (.var "ov")) 6025,   -- 6021
      .assign "ov" (.var "sn"),   -- 6022
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6023
      .jmp 6021,   -- 6024
      .br (.eq (.var "ov") (.lit 1)) 6028,   -- 6025
      .prim "vnode_release(dir)",   -- 6026
      .jmp 6028,   -- 6027
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 6028
      .jmp 6098,   -- 6029
      .jmp 6031,   -- 6030
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 6036,   -- 6031
      .assign "w" (.var "dir"),   -- 6032
      .assign "r" (.lit 0),   -- 6033
      .jmp 6098,   -- 6034
      .jmp 6036,   -- 6035
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 6060,   -- 6036
      .choose "m" (.lit 3),   -- 6037
      .br (.ne (.var "m") (.sym "NULL" 0)) 6059,   -- 6038
      .load "x" (Ref.at "mcov" (.var "m")),   -- 6039
      .br (.ne (.var "x") (.sym "NULL" 0)) 6043,   -- 6040
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 6041
      .jmp 6043,   -- 6042
      .assign "c" (.var "x"),   -- 6043
      .br (.ne (.var "c") (.sym "NULL" 0)) 6057,   -- 6044
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 6045
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6046
      .br (.ne (.var "sn") (.var "ov")) 6051,   -- 6047
      .assign "ov" (.var "sn"),   -- 6048
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6049
      .jmp 6047,   -- 6050
      .br (.eq (.var "ov") (.lit 1)) 6054,   -- 6051
      .prim "vnode_release(dir)",   -- 6052
      .jmp 6054,   -- 6053
      .assign "dir" (.var "c"),   -- 6054
      .choose "m" (.lit 3),   -- 6055
      .jmp 6058,   -- 6056
      .assign "m" (.sym "NULL" 0),   -- 6057
      .jmp 6038,   -- 6058
      .jmp 6060,   -- 6059
      .choose "w" (.lit 4),   -- 6060
      .br (.ne (.var "w") (.lit 0)) 6065,   -- 6061
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 6062
      .assign "r" (.lit 0),   -- 6063
      .jmp 6066,   -- 6064
      .assign "r" (.lit 1),   -- 6065
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 6066
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6067
      .br (.ne (.var "sn") (.var "ov")) 6072,   -- 6068
      .assign "ov" (.var "sn"),   -- 6069
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6070
      .jmp 6068,   -- 6071
      .br (.eq (.var "ov") (.lit 1)) 6075,   -- 6072
      .prim "vnode_release(dir)",   -- 6073
      .jmp 6075,   -- 6074
      .br (.ne (.var "r") (.lit 0)) 6078,   -- 6075
      .jmp 6098,   -- 6076
      .jmp 6078,   -- 6077
      .choose "m" (.lit 3),   -- 6078
      .br (.ne (.var "m") (.sym "NULL" 0)) 6098,   -- 6079
      .load "x" (Ref.at "mroot" (.var "m")),   -- 6080
      .br (.ne (.var "x") (.sym "NULL" 0)) 6084,   -- 6081
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 6082
      .jmp 6084,   -- 6083
      .assign "c" (.var "x"),   -- 6084
      .br (.ne (.var "c") (.sym "NULL" 0)) 6097,   -- 6085
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 6086
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6087
      .br (.ne (.var "sn") (.var "ov")) 6092,   -- 6088
      .assign "ov" (.var "sn"),   -- 6089
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6090
      .jmp 6088,   -- 6091
      .br (.eq (.var "ov") (.lit 1)) 6095,   -- 6092
      .prim "vnode_release(w)",   -- 6093
      .jmp 6095,   -- 6094
      .assign "w" (.var "c"),   -- 6095
      .jmp 6097,   -- 6096
      .jmp 6098,   -- 6097
      .br (.ne (.var "r") (.lit 0)) 6101,   -- 6098
      .jmp 6139,   -- 6099
      .jmp 6101,   -- 6100
      .choose "r" (.lit 2),   -- 6101
      .br (.ne (.var "r") (.lit 0)) 6114,   -- 6102
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 6103
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6104
      .br (.ne (.var "sn") (.var "ov")) 6109,   -- 6105
      .assign "ov" (.var "sn"),   -- 6106
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6107
      .jmp 6105,   -- 6108
      .br (.eq (.var "ov") (.lit 1)) 6112,   -- 6109
      .prim "vnode_release(w)",   -- 6110
      .jmp 6112,   -- 6111
      .jmp 6139,   -- 6112
      .jmp 6114,   -- 6113
      .choose "nd" (.lit 2),   -- 6114
      .br (.ne (.var "nd") (.lit 0)) 6128,   -- 6115
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 6116
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6117
      .br (.ne (.var "sn") (.var "ov")) 6122,   -- 6118
      .assign "ov" (.var "sn"),   -- 6119
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6120
      .jmp 6118,   -- 6121
      .br (.eq (.var "ov") (.lit 1)) 6125,   -- 6122
      .prim "vnode_release(w)",   -- 6123
      .jmp 6125,   -- 6124
      .assign "r" (.sym "ERR(ERANGE)" 1),   -- 6125
      .jmp 6139,   -- 6126
      .jmp 6128,   -- 6127
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 6128
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6129
      .br (.ne (.var "sn") (.var "ov")) 6134,   -- 6130
      .assign "ov" (.var "sn"),   -- 6131
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6132
      .jmp 6130,   -- 6133
      .br (.eq (.var "ov") (.lit 1)) 6137,   -- 6134
      .prim "vnode_release(cur)",   -- 6135
      .jmp 6137,   -- 6136
      .assign "cur" (.var "w"),   -- 6137
      .jmp 6014,   -- 6138
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 6139
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6140
      .br (.ne (.var "sn") (.var "ov")) 6145,   -- 6141
      .assign "ov" (.var "sn"),   -- 6142
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6143
      .jmp 6141,   -- 6144
      .br (.eq (.var "ov") (.lit 1)) 6148,   -- 6145
      .prim "vnode_release(cur)",   -- 6146
      .jmp 6148,   -- 6147
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 6148
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6149
      .br (.ne (.var "sn") (.var "ov")) 6154,   -- 6150
      .assign "ov" (.var "sn"),   -- 6151
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 6152
      .jmp 6150,   -- 6153
      .br (.eq (.var "ov") (.lit 1)) 6157,   -- 6154
      .prim "vnode_release(root)",   -- 6155
      .jmp 6157,   -- 6156
      .jmp 6159,   -- 6157
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 6158
      .jmp 6160,   -- 6159
      .jmp 0   -- 6160
    ]
-- END prog

def progN : Nat := 6161

set_option maxRecDepth 400000 in
theorem prog_eq : prog = progL := by decide +kernel

theorem progL_length : progL.length = progN := by decide +kernel

-- BEGIN phi
set_option maxRecDepth 100000 in
/-- Where vnode.lean's program stands while the joined one is at each
of its instructions. -/
def phiT : List Nat :=
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239,
   240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257,
   258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275,
   276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293,
   294, 295, 296, 297, 298, 299, 300, 301, 316, 303, 304, 305, 316, 307, 308, 309, 310, 311,
   312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 330,
   330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 343, 343, 344, 345, 346, 347,
   348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 359, 359, 360, 361, 362, 364, 364, 365,
   366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383,
   384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401,
   402, 403, 404, 406, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419,
   420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 438,
   438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455,
   456, 457, 458, 459, 460, 461, 463, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473,
   474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491,
   492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 503, 504, 505, 506, 507, 508, 509,
   510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 524, 537, 538,
   539, 540, 697, 0, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 697, 0,
   1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164,
   165, 166, 697, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139,
   141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 697, 0,
   1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248,
   249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266,
   267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284,
   285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 316,
   303, 304, 305, 316, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320,
   321, 322, 323, 324, 325, 326, 327, 328, 330, 330, 331, 332, 333, 334, 335, 336, 337, 338,
   339, 340, 341, 343, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356,
   357, 359, 359, 360, 361, 362, 364, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374,
   375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392,
   393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 406, 406, 407, 408, 409, 410,
   411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428,
   429, 430, 431, 432, 433, 434, 435, 436, 438, 438, 439, 440, 441, 442, 443, 444, 445, 446,
   447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 463, 463, 464,
   465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482,
   483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500,
   501, 503, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518,
   519, 520, 521, 522, 523, 524, 524, 537, 538, 539, 540, 697, 0, 1, 1, 1, 1, 1, 1, 116, 117,
   118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 697, 0, 1, 109, 110, 111, 112, 113, 114,
   697, 0, 1, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 697, 0, 1, 1, 1, 1, 1,
   1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 129, 130,
   131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148,
   149, 150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240,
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
   511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 524, 525, 526, 527,
   528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 697, 0, 1, 1, 1, 1, 1, 33,
   34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248,
   249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266,
   267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284,
   285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 316,
   303, 304, 305, 316, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320,
   321, 322, 323, 324, 325, 326, 327, 328, 330, 330, 331, 332, 333, 334, 335, 336, 337, 338,
   339, 340, 341, 343, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356,
   357, 359, 359, 360, 361, 362, 364, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374,
   375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392,
   393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 406, 406, 407, 408, 409, 410,
   411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428,
   429, 430, 431, 432, 433, 434, 435, 436, 438, 438, 439, 440, 441, 442, 443, 444, 445, 446,
   447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 463, 463, 464,
   465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482,
   483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500,
   501, 503, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518,
   519, 520, 521, 522, 523, 524, 524, 537, 538, 539, 540, 697, 0, 1, 1, 116, 117, 118, 119, 120,
   121, 122, 123, 124, 125, 126, 127, 697, 0, 1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1,
   1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 697, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130,
   131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148,
   149, 150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238,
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
   509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 524, 537,
   538, 539, 540, 697, 0, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125,
   126, 127, 697, 0, 1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 1, 158, 159, 160,
   161, 162, 163, 164, 165, 166, 697, 0, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40,
   41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138,
   139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156,
   697, 0, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248,
   249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266,
   267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284,
   285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 316,
   303, 304, 305, 316, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320,
   321, 322, 323, 324, 325, 326, 327, 328, 330, 330, 331, 332, 333, 334, 335, 336, 337, 338,
   339, 340, 341, 343, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356,
   357, 359, 359, 360, 361, 362, 364, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374,
   375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392,
   393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 406, 406, 407, 408, 409, 410,
   411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428,
   429, 430, 431, 432, 433, 434, 435, 436, 438, 438, 439, 440, 441, 442, 443, 444, 445, 446,
   447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 463, 463, 464,
   465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482,
   483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500,
   501, 503, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518,
   519, 520, 521, 522, 523, 524, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535,
   536, 537, 538, 539, 540, 697, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43,
   44, 45, 46, 697, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124,
   125, 126, 127, 697, 0, 1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 158, 159, 160,
   161, 162, 163, 164, 165, 166, 697, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39,
   40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139,
   141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 697, 0,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245,
   246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263,
   264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281,
   282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299,
   300, 301, 316, 303, 304, 305, 316, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317,
   318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 330, 330, 331, 332, 333, 334, 335,
   336, 337, 338, 339, 340, 341, 343, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353,
   354, 355, 356, 357, 359, 359, 360, 361, 362, 364, 364, 365, 366, 367, 368, 369, 370, 371,
   372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389,
   390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 406, 406, 407,
   408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425,
   426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 438, 438, 439, 440, 441, 442, 443,
   444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461,
   463, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479,
   480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497,
   498, 499, 500, 501, 503, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515,
   516, 517, 518, 519, 520, 521, 522, 523, 524, 524, 537, 538, 539, 540, 697, 0, 1, 1, 116, 117,
   118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 697, 0, 1, 109, 110, 111, 112, 113, 114,
   697, 0, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 697, 0, 1, 1, 1, 1, 1, 1,
   1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146,
   147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 1, 1, 233, 234, 235, 236,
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
   524, 537, 538, 539, 540, 697, 0, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123,
   124, 125, 126, 127, 697, 0, 1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 1, 158,
   159, 160, 161, 162, 163, 164, 165, 166, 697, 0, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38,
   39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135, 136,
   137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154,
   155, 156, 697, 0, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246,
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
   517, 518, 519, 520, 521, 522, 523, 524, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533,
   534, 535, 536, 537, 538, 539, 540, 697, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41,
   42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240,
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
   540, 697, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0,
   1, 1, 1, 13, 14, 15, 16, 17, 18, 697, 0, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44,
   45, 46, 697, 0, 1, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 697, 0, 1, 33, 34, 35, 36,
   37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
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
   520, 521, 522, 523, 524, 524, 537, 538, 539, 540, 697, 0, 1, 1, 116, 117, 118, 119, 120, 121,
   122, 123, 124, 125, 126, 127, 697, 0, 1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1,
   158, 159, 160, 161, 162, 163, 164, 165, 166, 697, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132,
   133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150,
   151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240,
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
   540, 697, 0, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127,
   697, 0, 1, 109, 110, 111, 112, 113, 114, 697, 0, 1, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162,
   163, 164, 165, 166, 697, 0, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43,
   44, 45, 46, 697, 0, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141,
   141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1,
   233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250,
   251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268,
   269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286,
   287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 316, 303, 304,
   305, 316, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322,
   323, 324, 325, 326, 327, 328, 330, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340,
   341, 343, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 359,
   359, 360, 361, 362, 364, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376,
   377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394,
   395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 406, 406, 407, 408, 409, 410, 411, 412,
   413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430,
   431, 432, 433, 434, 435, 436, 438, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448,
   449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 463, 463, 464, 465, 466,
   467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484,
   485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503,
   503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520,
   521, 522, 523, 524, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537,
   538, 539, 540, 697, 0, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
   46, 697, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1,
   1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 1,
   33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 48, 49, 50, 51,
   52, 53, 54, 55, 56, 57, 58, 59, 61, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 74,
   75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 90, 91, 92, 93, 94, 697, 0, 1, 1,
   1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1, 109, 110, 111,
   112, 113, 114, 697, 0, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141,
   142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 1,
   1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146,
   147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 697, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 697, 0, 1, 13,
   14, 15, 16, 17, 18, 697, 0, 1, 1, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552,
   553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 568, 568, 569, 570,
   571, 573, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588,
   589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606,
   607, 608, 609, 610, 611, 612, 613, 615, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624,
   625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 638, 638, 639, 640, 641, 642,
   643, 644, 645, 646, 647, 648, 649, 651, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660,
   661, 662, 663, 665, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678,
   679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696,
   697, 0, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 697, 0, 1, 1, 1, 1,
   1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
   24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
   47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 61, 62, 63, 64, 65, 66, 67, 68, 69,
   70, 71, 72, 74, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 90, 91, 92,
   93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112,
   113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130,
   131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148,
   149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166,
   167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 179, 179, 180, 181, 182, 183, 184,
   185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202,
   203, 204, 205, 206, 207, 209, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220,
   221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238,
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
   509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526,
   527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544,
   545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562,
   563, 564, 565, 566, 568, 568, 569, 570, 571, 573, 573, 574, 575, 576, 577, 578, 579, 580,
   581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598,
   599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 615, 615, 616,
   617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634,
   635, 636, 638, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 651, 651, 652,
   653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 665, 665, 666, 667, 668, 669, 670,
   671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688,
   689, 690, 691, 692, 693, 694, 695, 696, 697]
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
  245) (.node (some 277) (.node (some 341) (.node (some 469) (.node (some 344) (.node (some 452)
  (.node (some 344) (.node (some 425) .nil .nil) (.node (some 680) .nil .nil)) (.node (some 120)
  (.node (some 79) .nil .nil) .nil)) (.node (some 236) (.node (some 411) (.node (some 112) .nil
  .nil) .nil) (.node (some 310) (.node (some 168) .nil .nil) .nil))) (.node (some 0) (.node
  (some 361) (.node (some 1) (.node (some 300) .nil .nil) .nil) (.node (some 394) (.node (some
  636) .nil .nil) .nil)) (.node (some 492) (.node (some 286) (.node (some 408) .nil .nil) .nil)
  (.node (some 34) (.node (some 424) .nil .nil) .nil)))) (.node (some 146) (.node (some 472)
  (.node (some 233) (.node (some 472) (.node (some 113) .nil .nil) .nil) (.node (some 266)
  (.node (some 1) .nil .nil) .nil)) (.node (some 364) (.node (some 121) (.node (some 280) .nil
  .nil) .nil) (.node (some 438) (.node (some 296) .nil .nil) .nil))) (.node (some 324) (.node
  (some 489) (.node (some 283) (.node (some 428) .nil .nil) .nil) (.node (some 522) (.node (some
  40) .nil .nil) .nil)) (.node (some 144) (.node (some 414) (.node (some 535) .nil .nil) .nil)
  (.node (some 297) (.node (some 552) .nil .nil) .nil))))) (.node (some 406) (.node (some 1)
  (.node (some 408) (.node (some 516) (.node (some 408) (.node (some 489) .nil .nil) .nil)
  (.node (some 130) (.node (some 143) .nil .nil) .nil)) (.node (some 300) (.node (some 475)
  (.node (some 144) .nil .nil) .nil) (.node (some 374) (.node (some 232) .nil .nil) .nil)))
  (.node (some 260) (.node (some 425) (.node (some 154) (.node (some 364) .nil .nil) .nil)
  (.node (some 458) (.node (some 1) .nil .nil) .nil)) (.node (some 112) (.node (some 350) (.node
  (some 472) .nil .nil) .nil) (.node (some 233) (.node (some 488) .nil .nil) .nil)))) (.node
  (some 280) (.node (some 1) (.node (some 297) (.node (some 535) (.node (some 236) .nil .nil)
  .nil) (.node (some 330) (.node (some 573) .nil .nil) .nil)) (.node (some 428) (.node (some
  152) (.node (some 344) .nil .nil) .nil) (.node (some 503) (.node (some 360) .nil .nil) .nil)))
  (.node (some 388) (.node (some 113) (.node (some 347) (.node (some 492) .nil .nil) .nil)
  (.node (some 246) (.node (some 104) .nil .nil) .nil)) (.node (some 280) (.node (some 478)
  (.node (some 41) .nil .nil) .nil) (.node (some 361) (.node (some 616) .nil .nil) .nil))))))
  (.node (some 309) (.node (some 373) (.node (some 501) (.node (some 376) (.node (some 484)
  (.node (some 376) (.node (some 457) .nil .nil) .nil) (.node (some 165) (.node (some 44) .nil
  .nil) .nil)) (.node (some 268) (.node (some 443) (.node (some 36) .nil .nil) .nil) (.node
  (some 343) (.node (some 200) .nil .nil) .nil))) (.node (some 156) (.node (some 393) (.node
  (some 43) (.node (some 332) .nil .nil) .nil) (.node (some 426) (.node (some 668) .nil .nil)
  .nil)) (.node (some 524) (.node (some 318) (.node (some 440) .nil .nil) .nil) (.node (some 34)
  (.node (some 456) .nil .nil) .nil)))) (.node (some 248) (.node (some 504) (.node (some 265)
  (.node (some 504) (.node (some 134) .nil .nil) .nil) (.node (some 298) (.node (some 1) .nil
  .nil) .nil)) (.node (some 396) (.node (some 697) (.node (some 312) .nil .nil) .nil) (.node
  (some 470) (.node (some 328) .nil .nil) .nil))) (.node (some 356) (.node (some 521) (.node
  (some 315) (.node (some 460) .nil .nil) .nil) (.node (some 38) (.node (some 72) .nil .nil)
  .nil)) (.node (some 248) (.node (some 446) (.node (some 1) .nil .nil) .nil) (.node (some 330)
  (.node (some 584) .nil .nil) .nil))))) (.node (some 438) (.node (some 161) (.node (some 440)
  (.node (some 1) (.node (some 440) (.node (some 521) .nil .nil) .nil) (.node (some 234) (.node
  (some 141) .nil .nil) .nil)) (.node (some 332) (.node (some 507) (.node (some 248) .nil .nil)
  .nil) (.node (some 406) (.node (some 264) .nil .nil) .nil))) (.node (some 292) (.node (some
  457) (.node (some 251) (.node (some 396) .nil .nil) .nil) (.node (some 490) (.node (some 8)
  .nil .nil) .nil)) (.node (some 36) (.node (some 382) (.node (some 504) .nil .nil) .nil) (.node
  (some 265) (.node (some 520) .nil .nil) .nil)))) (.node (some 312) (.node (some 159) (.node
  (some 330) (.node (some 1) (.node (some 268) .nil .nil) .nil) (.node (some 362) (.node (some
  604) .nil .nil) .nil)) (.node (some 460) (.node (some 254) (.node (some 376) .nil .nil) .nil)
  (.node (some 1) (.node (some 392) .nil .nil) .nil))) (.node (some 420) (.node (some 134)
  (.node (some 379) (.node (some 524) .nil .nil) .nil) (.node (some 278) (.node (some 136) .nil
  .nil) .nil)) (.node (some 312) (.node (some 510) (.node (some 1) .nil .nil) .nil) (.node (some
  393) (.node (some 648) .nil .nil) .nil))))))) (.node (some 261) (.node (some 293) (.node (some
  357) (.node (some 485) (.node (some 360) (.node (some 468) (.node (some 360) (.node (some 441)
  .nil .nil) (.node (some 696) .nil .nil)) (.node (some 114) (.node (some 697) .nil .nil) .nil))
  (.node (some 252) (.node (some 427) (.node (some 163) .nil .nil) .nil) (.node (some 326)
  (.node (some 184) .nil .nil) .nil))) (.node (some 141) (.node (some 377) (.node (some 1)
  (.node (some 316) .nil .nil) .nil) (.node (some 410) (.node (some 652) .nil .nil) .nil))
  (.node (some 508) (.node (some 316) (.node (some 424) .nil .nil) .nil) (.node (some 20) (.node
  (some 440) .nil .nil) .nil)))) (.node (some 1) (.node (some 488) (.node (some 249) (.node
  (some 488) (.node (some 165) .nil .nil) .nil) (.node (some 282) (.node (some 28) .nil .nil)
  .nil)) (.node (some 380) (.node (some 697) (.node (some 296) .nil .nil) .nil) (.node (some
  454) (.node (some 312) .nil .nil) .nil))) (.node (some 340) (.node (some 505) (.node (some
  299) (.node (some 444) .nil .nil) .nil) (.node (some 537) (.node (some 56) .nil .nil) .nil))
  (.node (some 1) (.node (some 430) (.node (some 35) .nil .nil) .nil) (.node (some 313) (.node
  (some 568) .nil .nil) .nil))))) (.node (some 421) (.node (some 109) (.node (some 424) (.node
  (some 531) (.node (some 424) (.node (some 505) .nil .nil) .nil) (.node (some 146) (.node (some
  1) .nil .nil) .nil)) (.node (some 316) (.node (some 491) (.node (some 1) .nil .nil) .nil)
  (.node (some 390) (.node (some 248) .nil .nil) .nil))) (.node (some 276) (.node (some 441)
  (.node (some 235) (.node (some 380) .nil .nil) .nil) (.node (some 474) (.node (some 697) .nil
  .nil) .nil)) (.node (some 163) (.node (some 366) (.node (some 488) .nil .nil) .nil) (.node
  (some 249) (.node (some 504) .nil .nil) .nil)))) (.node (some 296) (.node (some 1) (.node
  (some 313) (.node (some 36) (.node (some 252) .nil .nil) .nil) (.node (some 346) (.node (some
  588) .nil .nil) .nil)) (.node (some 444) (.node (some 238) (.node (some 360) .nil .nil) .nil)
  (.node (some 518) (.node (some 376) .nil .nil) .nil))) (.node (some 404) (.node (some 165)
  (.node (some 364) (.node (some 508) .nil .nil) .nil) (.node (some 262) (.node (some 120) .nil
  .nil) .nil)) (.node (some 296) (.node (some 494) (.node (some 36) .nil .nil) .nil) (.node
  (some 377) (.node (some 632) .nil .nil) .nil)))))) (.node (some 325) (.node (some 389) (.node
  (some 517) (.node (some 392) (.node (some 500) (.node (some 392) (.node (some 473) .nil .nil)
  .nil) (.node (some 38) (.node (some 0) .nil .nil) .nil)) (.node (some 284) (.node (some 459)
  (.node (some 1) .nil .nil) .nil) (.node (some 359) (.node (some 216) .nil .nil) .nil))) (.node
  (some 244) (.node (some 409) (.node (some 138) (.node (some 348) .nil .nil) .nil) (.node (some
  442) (.node (some 684) .nil .nil) .nil)) (.node (some 118) (.node (some 334) (.node (some 456)
  .nil .nil) .nil) (.node (some 1) (.node (some 472) .nil .nil) .nil)))) (.node (some 264)
  (.node (some 520) (.node (some 281) (.node (some 520) (.node (some 150) .nil .nil) .nil)
  (.node (some 314) (.node (some 556) .nil .nil) .nil)) (.node (some 412) (.node (some 136)
  (.node (some 328) .nil .nil) .nil) (.node (some 486) (.node (some 344) .nil .nil) .nil)))
  (.node (some 372) (.node (some 119) (.node (some 331) (.node (some 476) .nil .nil) .nil)
  (.node (some 1) (.node (some 88) .nil .nil) .nil)) (.node (some 264) (.node (some 463) (.node
  (some 46) .nil .nil) .nil) (.node (some 345) (.node (some 600) .nil .nil) .nil))))) (.node
  (some 453) (.node (some 130) (.node (some 456) (.node (some 0) (.node (some 456) (.node (some
  119) .nil .nil) .nil) (.node (some 250) (.node (some 697) .nil .nil) .nil)) (.node (some 348)
  (.node (some 523) (.node (some 264) .nil .nil) .nil) (.node (some 422) (.node (some 280) .nil
  .nil) .nil))) (.node (some 308) (.node (some 473) (.node (some 267) (.node (some 412) .nil
  .nil) .nil) (.node (some 506) (.node (some 24) .nil .nil) .nil)) (.node (some 1) (.node (some
  398) (.node (some 520) .nil .nil) .nil) (.node (some 281) (.node (some 536) .nil .nil)
  .nil)))) (.node (some 328) (.node (some 1) (.node (some 345) (.node (some 126) (.node (some
  284) .nil .nil) .nil) (.node (some 378) (.node (some 620) .nil .nil) .nil)) (.node (some 476)
  (.node (some 270) (.node (some 392) .nil .nil) .nil) (.node (some 46) (.node (some 408) .nil
  .nil) .nil))) (.node (some 436) (.node (some 150) (.node (some 395) (.node (some 118) .nil
  .nil) .nil) (.node (some 294) (.node (some 152) .nil .nil) .nil)) (.node (some 328) (.node
  (some 537) (.node (some 63) .nil .nil) .nil) (.node (some 409) (.node (some 665) .nil .nil)
  .nil)))))))) (.node (some 237) (.node (some 253) (.node (some 285) (.node (some 349) (.node
  (some 477) (.node (some 352) (.node (some 460) (.node (some 352) (.node (some 433) .nil .nil)
  (.node (some 688) .nil .nil)) (.node (some 697) (.node (some 87) .nil .nil) .nil)) (.node
  (some 244) (.node (some 419) (.node (some 1) .nil .nil) .nil) (.node (some 318) (.node (some
  176) .nil .nil) .nil))) (.node (some 132) (.node (some 369) (.node (some 164) (.node (some
  308) .nil .nil) .nil) (.node (some 402) (.node (some 644) .nil .nil) .nil)) (.node (some 500)
  (.node (some 294) (.node (some 416) .nil .nil) .nil) (.node (some 42) (.node (some 432) .nil
  .nil) .nil)))) (.node (some 154) (.node (some 480) (.node (some 241) (.node (some 480) (.node
  (some 1) .nil .nil) .nil) (.node (some 274) (.node (some 20) .nil .nil) .nil)) (.node (some
  372) (.node (some 0) (.node (some 288) .nil .nil) .nil) (.node (some 446) (.node (some 304)
  .nil .nil) .nil))) (.node (some 332) (.node (some 497) (.node (some 291) (.node (some 436)
  .nil .nil) .nil) (.node (some 529) (.node (some 48) .nil .nil) .nil)) (.node (some 152) (.node
  (some 422) (.node (some 1) .nil .nil) .nil) (.node (some 305) (.node (some 560) .nil .nil)
  .nil))))) (.node (some 413) (.node (some 123) (.node (some 416) (.node (some 524) (.node (some
  416) (.node (some 497) .nil .nil) .nil) (.node (some 138) (.node (some 151) .nil .nil) .nil))
  (.node (some 308) (.node (some 483) (.node (some 152) .nil .nil) .nil) (.node (some 382)
  (.node (some 240) .nil .nil) .nil))) (.node (some 268) (.node (some 433) (.node (some 1)
  (.node (some 372) .nil .nil) .nil) (.node (some 466) (.node (some 39) .nil .nil) .nil)) (.node
  (some 1) (.node (some 359) (.node (some 480) .nil .nil) .nil) (.node (some 241) (.node (some
  496) .nil .nil) .nil)))) (.node (some 288) (.node (some 122) (.node (some 305) (.node (some 1)
  (.node (some 244) .nil .nil) .nil) (.node (some 338) (.node (some 580) .nil .nil) .nil))
  (.node (some 436) (.node (some 1) (.node (some 352) .nil .nil) .nil) (.node (some 510) (.node
  (some 368) .nil .nil) .nil))) (.node (some 396) (.node (some 1) (.node (some 355) (.node (some
  500) .nil .nil) .nil) (.node (some 254) (.node (some 112) .nil .nil) .nil)) (.node (some 288)
  (.node (some 486) (.node (some 1) .nil .nil) .nil) (.node (some 369) (.node (some 624) .nil
  .nil) .nil)))))) (.node (some 317) (.node (some 381) (.node (some 509) (.node (some 384)
  (.node (some 492) (.node (some 384) (.node (some 465) .nil .nil) .nil) (.node (some 1) (.node
  (some 1) .nil .nil) .nil)) (.node (some 276) (.node (some 451) (.node (some 44) .nil .nil)
  .nil) (.node (some 350) (.node (some 209) .nil .nil) .nil))) (.node (some 236) (.node (some
  401) (.node (some 130) (.node (some 340) .nil .nil) .nil) (.node (some 434) (.node (some 676)
  .nil .nil) .nil)) (.node (some 1) (.node (some 326) (.node (some 448) .nil .nil) .nil) (.node
  (some 42) (.node (some 464) .nil .nil) .nil)))) (.node (some 256) (.node (some 512) (.node
  (some 273) (.node (some 512) (.node (some 142) .nil .nil) .nil) (.node (some 316) (.node (some
  548) .nil .nil) .nil)) (.node (some 404) (.node (some 1) (.node (some 320) .nil .nil) .nil)
  (.node (some 478) (.node (some 336) .nil .nil) .nil))) (.node (some 364) (.node (some 540)
  (.node (some 323) (.node (some 468) .nil .nil) .nil) (.node (some 46) (.node (some 80) .nil
  .nil) .nil)) (.node (some 256) (.node (some 454) (.node (some 38) .nil .nil) .nil) (.node
  (some 337) (.node (some 592) .nil .nil) .nil))))) (.node (some 445) (.node (some 1) (.node
  (some 448) (.node (some 40) (.node (some 448) (.node (some 540) .nil .nil) .nil) (.node (some
  242) (.node (some 149) .nil .nil) .nil)) (.node (some 340) (.node (some 515) (.node (some 256)
  .nil .nil) .nil) (.node (some 414) (.node (some 272) .nil .nil) .nil))) (.node (some 300)
  (.node (some 465) (.node (some 259) (.node (some 404) .nil .nil) .nil) (.node (some 498)
  (.node (some 16) .nil .nil) .nil)) (.node (some 44) (.node (some 390) (.node (some 512) .nil
  .nil) .nil) (.node (some 273) (.node (some 528) .nil .nil) .nil)))) (.node (some 320) (.node
  (some 697) (.node (some 337) (.node (some 118) (.node (some 276) .nil .nil) .nil) (.node (some
  370) (.node (some 612) .nil .nil) .nil)) (.node (some 468) (.node (some 262) (.node (some 384)
  .nil .nil) .nil) (.node (some 38) (.node (some 400) .nil .nil) .nil))) (.node (some 428)
  (.node (some 142) (.node (some 387) (.node (some 1) .nil .nil) .nil) (.node (some 286) (.node
  (some 144) .nil .nil) .nil)) (.node (some 320) (.node (some 518) (.node (some 55) .nil .nil)
  .nil) (.node (some 401) (.node (some 656) .nil .nil) .nil))))))) (.node (some 269) (.node
  (some 301) (.node (some 365) (.node (some 493) (.node (some 368) (.node (some 476) (.node
  (some 368) (.node (some 449) .nil .nil) .nil) (.node (some 1) (.node (some 36) .nil .nil)
  .nil)) (.node (some 260) (.node (some 435) (.node (some 1) .nil .nil) .nil) (.node (some 334)
  (.node (some 192) .nil .nil) .nil))) (.node (some 148) (.node (some 385) (.node (some 35)
  (.node (some 324) .nil .nil) .nil) (.node (some 418) (.node (some 660) .nil .nil) .nil))
  (.node (some 516) (.node (some 310) (.node (some 432) .nil .nil) .nil) (.node (some 28) (.node
  (some 448) .nil .nil) .nil)))) (.node (some 240) (.node (some 496) (.node (some 257) (.node
  (some 496) (.node (some 1) .nil .nil) .nil) (.node (some 290) (.node (some 14) .nil .nil)
  .nil)) (.node (some 388) (.node (some 159) (.node (some 304) .nil .nil) .nil) (.node (some
  463) (.node (some 320) .nil .nil) .nil))) (.node (some 348) (.node (some 513) (.node (some
  307) (.node (some 452) .nil .nil) .nil) (.node (some 1) (.node (some 64) .nil .nil) .nil))
  (.node (some 240) (.node (some 438) (.node (some 43) .nil .nil) .nil) (.node (some 321) (.node
  (some 576) .nil .nil) .nil))))) (.node (some 429) (.node (some 1) (.node (some 432) (.node
  (some 539) (.node (some 432) (.node (some 513) .nil .nil) .nil) (.node (some 154) (.node (some
  133) .nil .nil) .nil)) (.node (some 324) (.node (some 499) (.node (some 240) .nil .nil) .nil)
  (.node (some 398) (.node (some 256) .nil .nil) .nil))) (.node (some 284) (.node (some 449)
  (.node (some 243) (.node (some 388) .nil .nil) .nil) (.node (some 482) (.node (some 1) .nil
  .nil) .nil)) (.node (some 1) (.node (some 374) (.node (some 496) .nil .nil) .nil) (.node (some
  257) (.node (some 512) .nil .nil) .nil)))) (.node (some 304) (.node (some 0) (.node (some 321)
  (.node (some 44) (.node (some 260) .nil .nil) .nil) (.node (some 354) (.node (some 596) .nil
  .nil) .nil)) (.node (some 452) (.node (some 246) (.node (some 368) .nil .nil) .nil) (.node
  (some 537) (.node (some 384) .nil .nil) .nil))) (.node (some 412) (.node (some 1) (.node (some
  371) (.node (some 516) .nil .nil) .nil) (.node (some 270) (.node (some 128) .nil .nil) .nil))
  (.node (some 304) (.node (some 503) (.node (some 44) .nil .nil) .nil) (.node (some 385) (.node
  (some 640) .nil .nil) .nil)))))) (.node (some 333) (.node (some 397) (.node (some 524) (.node
  (some 400) (.node (some 508) (.node (some 400) (.node (some 481) .nil .nil) .nil) (.node (some
  46) (.node (some 135) .nil .nil) .nil)) (.node (some 292) (.node (some 467) (.node (some 136)
  .nil .nil) .nil) (.node (some 366) (.node (some 224) .nil .nil) .nil))) (.node (some 252)
  (.node (some 417) (.node (some 146) (.node (some 356) .nil .nil) .nil) (.node (some 450)
  (.node (some 692) .nil .nil) .nil)) (.node (some 126) (.node (some 343) (.node (some 464) .nil
  .nil) .nil) (.node (some 1) (.node (some 480) .nil .nil) .nil)))) (.node (some 272) (.node
  (some 539) (.node (some 289) (.node (some 527) (.node (some 0) .nil .nil) .nil) (.node (some
  322) (.node (some 564) .nil .nil) .nil)) (.node (some 420) (.node (some 144) (.node (some 336)
  .nil .nil) .nil) (.node (some 494) (.node (some 352) .nil .nil) .nil))) (.node (some 380)
  (.node (some 127) (.node (some 339) (.node (some 484) .nil .nil) .nil) (.node (some 238)
  (.node (some 96) .nil .nil) .nil)) (.node (some 272) (.node (some 470) (.node (some 33) .nil
  .nil) .nil) (.node (some 353) (.node (some 608) .nil .nil) .nil))))) (.node (some 461) (.node
  (some 138) (.node (some 464) (.node (some 1) (.node (some 464) (.node (some 127) .nil .nil)
  .nil) (.node (some 258) (.node (some 1) .nil .nil) .nil)) (.node (some 356) (.node (some 0)
  (.node (some 272) .nil .nil) .nil) (.node (some 430) (.node (some 288) .nil .nil) .nil)))
  (.node (some 316) (.node (some 481) (.node (some 275) (.node (some 420) .nil .nil) .nil)
  (.node (some 514) (.node (some 32) .nil .nil) .nil)) (.node (some 136) (.node (some 406)
  (.node (some 527) .nil .nil) .nil) (.node (some 289) (.node (some 544) .nil .nil) .nil))))
  (.node (some 336) (.node (some 40) (.node (some 353) (.node (some 112) (.node (some 292) .nil
  .nil) .nil) (.node (some 386) (.node (some 628) .nil .nil) .nil)) (.node (some 484) (.node
  (some 278) (.node (some 400) .nil .nil) .nil) (.node (some 15) (.node (some 416) .nil .nil)
  .nil))) (.node (some 444) (.node (some 0) (.node (some 403) (.node (some 126) .nil .nil) .nil)
  (.node (some 316) (.node (some 160) .nil .nil) .nil)) (.node (some 336) (.node (some 1) (.node
  (some 71) .nil .nil) .nil) (.node (some 417) (.node (some 672) .nil .nil) .nil))))))))) (.node
  (some 1) (.node (some 233) (.node (some 249) (.node (some 281) (.node (some 345) (.node (some
  473) (.node (some 348) (.node (some 456) (.node (some 348) (.node (some 429) .nil .nil) (.node
  (some 684) .nil .nil)) (.node (some 124) (.node (some 83) .nil .nil) .nil)) (.node (some 240)
  (.node (some 415) (.node (some 0) .nil .nil) .nil) (.node (some 314) (.node (some 172) .nil
  .nil) .nil))) (.node (some 1) (.node (some 365) (.node (some 160) (.node (some 304) .nil .nil)
  .nil) (.node (some 398) (.node (some 640) .nil .nil) .nil)) (.node (some 496) (.node (some
  290) (.node (some 412) .nil .nil) .nil) (.node (some 38) (.node (some 428) .nil .nil) .nil))))
  (.node (some 150) (.node (some 476) (.node (some 237) (.node (some 476) (.node (some 1) .nil
  .nil) .nil) (.node (some 270) (.node (some 1) .nil .nil) .nil)) (.node (some 368) (.node (some
  125) (.node (some 284) .nil .nil) .nil) (.node (some 442) (.node (some 300) .nil .nil) .nil)))
  (.node (some 328) (.node (some 493) (.node (some 287) (.node (some 432) .nil .nil) .nil)
  (.node (some 525) (.node (some 44) .nil .nil) .nil)) (.node (some 148) (.node (some 418)
  (.node (some 539) .nil .nil) .nil) (.node (some 301) (.node (some 556) .nil .nil) .nil)))))
  (.node (some 409) (.node (some 119) (.node (some 412) (.node (some 520) (.node (some 412)
  (.node (some 493) .nil .nil) .nil) (.node (some 134) (.node (some 147) .nil .nil) .nil))
  (.node (some 304) (.node (some 479) (.node (some 148) .nil .nil) .nil) (.node (some 378)
  (.node (some 236) .nil .nil) .nil))) (.node (some 264) (.node (some 429) (.node (some 0)
  (.node (some 368) .nil .nil) .nil) (.node (some 463) (.node (some 35) .nil .nil) .nil)) (.node
  (some 0) (.node (some 354) (.node (some 476) .nil .nil) .nil) (.node (some 237) (.node (some
  492) .nil .nil) .nil)))) (.node (some 284) (.node (some 118) (.node (some 301) (.node (some
  539) (.node (some 240) .nil .nil) .nil) (.node (some 334) (.node (some 576) .nil .nil) .nil))
  (.node (some 432) (.node (some 156) (.node (some 348) .nil .nil) .nil) (.node (some 506)
  (.node (some 364) .nil .nil) .nil))) (.node (some 392) (.node (some 1) (.node (some 351)
  (.node (some 496) .nil .nil) .nil) (.node (some 250) (.node (some 108) .nil .nil) .nil))
  (.node (some 284) (.node (some 482) (.node (some 45) .nil .nil) .nil) (.node (some 365) (.node
  (some 620) .nil .nil) .nil)))))) (.node (some 313) (.node (some 377) (.node (some 505) (.node
  (some 380) (.node (some 488) (.node (some 380) (.node (some 461) .nil .nil) .nil) (.node (some
  1) (.node (some 0) .nil .nil) .nil)) (.node (some 272) (.node (some 447) (.node (some 40) .nil
  .nil) .nil) (.node (some 346) (.node (some 204) .nil .nil) .nil))) (.node (some 1) (.node
  (some 397) (.node (some 697) (.node (some 336) .nil .nil) .nil) (.node (some 430) (.node (some
  672) .nil .nil) .nil)) (.node (some 539) (.node (some 322) (.node (some 444) .nil .nil) .nil)
  (.node (some 38) (.node (some 460) .nil .nil) .nil)))) (.node (some 252) (.node (some 508)
  (.node (some 269) (.node (some 508) (.node (some 138) .nil .nil) .nil) (.node (some 316)
  (.node (some 544) .nil .nil) .nil)) (.node (some 400) (.node (some 1) (.node (some 316) .nil
  .nil) .nil) (.node (some 474) (.node (some 332) .nil .nil) .nil))) (.node (some 360) (.node
  (some 524) (.node (some 319) (.node (some 464) .nil .nil) .nil) (.node (some 42) (.node (some
  76) .nil .nil) .nil)) (.node (some 252) (.node (some 450) (.node (some 34) .nil .nil) .nil)
  (.node (some 333) (.node (some 588) .nil .nil) .nil))))) (.node (some 441) (.node (some 165)
  (.node (some 444) (.node (some 36) (.node (some 444) (.node (some 524) .nil .nil) .nil) (.node
  (some 238) (.node (some 145) .nil .nil) .nil)) (.node (some 336) (.node (some 511) (.node
  (some 252) .nil .nil) .nil) (.node (some 410) (.node (some 268) .nil .nil) .nil))) (.node
  (some 296) (.node (some 461) (.node (some 255) (.node (some 400) .nil .nil) .nil) (.node (some
  494) (.node (some 12) .nil .nil) .nil)) (.node (some 40) (.node (some 386) (.node (some 508)
  .nil .nil) .nil) (.node (some 269) (.node (some 524) .nil .nil) .nil)))) (.node (some 316)
  (.node (some 163) (.node (some 333) (.node (some 1) (.node (some 272) .nil .nil) .nil) (.node
  (some 366) (.node (some 608) .nil .nil) .nil)) (.node (some 464) (.node (some 258) (.node
  (some 380) .nil .nil) .nil) (.node (some 34) (.node (some 396) .nil .nil) .nil))) (.node (some
  424) (.node (some 138) (.node (some 383) (.node (some 539) .nil .nil) .nil) (.node (some 282)
  (.node (some 141) .nil .nil) .nil)) (.node (some 316) (.node (some 514) (.node (some 51) .nil
  .nil) .nil) (.node (some 397) (.node (some 652) .nil .nil) .nil))))))) (.node (some 265)
  (.node (some 297) (.node (some 361) (.node (some 489) (.node (some 364) (.node (some 472)
  (.node (some 364) (.node (some 445) .nil .nil) .nil) (.node (some 1) (.node (some 1) .nil
  .nil) .nil)) (.node (some 256) (.node (some 431) (.node (some 697) .nil .nil) .nil) (.node
  (some 330) (.node (some 188) .nil .nil) .nil))) (.node (some 144) (.node (some 381) (.node
  (some 1) (.node (some 320) .nil .nil) .nil) (.node (some 414) (.node (some 656) .nil .nil)
  .nil)) (.node (some 512) (.node (some 316) (.node (some 428) .nil .nil) .nil) (.node (some 24)
  (.node (some 444) .nil .nil) .nil)))) (.node (some 236) (.node (some 492) (.node (some 253)
  (.node (some 492) (.node (some 1) .nil .nil) .nil) (.node (some 286) (.node (some 697) .nil
  .nil) .nil)) (.node (some 384) (.node (some 1) (.node (some 300) .nil .nil) .nil) (.node (some
  458) (.node (some 316) .nil .nil) .nil))) (.node (some 344) (.node (some 509) (.node (some
  303) (.node (some 448) .nil .nil) .nil) (.node (some 697) (.node (some 61) .nil .nil) .nil))
  (.node (some 236) (.node (some 434) (.node (some 39) .nil .nil) .nil) (.node (some 317) (.node
  (some 573) .nil .nil) .nil))))) (.node (some 425) (.node (some 113) (.node (some 428) (.node
  (some 535) (.node (some 428) (.node (some 509) .nil .nil) .nil) (.node (some 150) (.node (some
  129) .nil .nil) .nil)) (.node (some 320) (.node (some 495) (.node (some 236) .nil .nil) .nil)
  (.node (some 394) (.node (some 252) .nil .nil) .nil))) (.node (some 280) (.node (some 445)
  (.node (some 239) (.node (some 384) .nil .nil) .nil) (.node (some 478) (.node (some 1) .nil
  .nil) .nil)) (.node (some 697) (.node (some 370) (.node (some 492) .nil .nil) .nil) (.node
  (some 253) (.node (some 508) .nil .nil) .nil)))) (.node (some 300) (.node (some 112) (.node
  (some 317) (.node (some 40) (.node (some 256) .nil .nil) .nil) (.node (some 350) (.node (some
  592) .nil .nil) .nil)) (.node (some 448) (.node (some 242) (.node (some 364) .nil .nil) .nil)
  (.node (some 522) (.node (some 380) .nil .nil) .nil))) (.node (some 408) (.node (some 1)
  (.node (some 367) (.node (some 512) .nil .nil) .nil) (.node (some 266) (.node (some 124) .nil
  .nil) .nil)) (.node (some 300) (.node (some 498) (.node (some 40) .nil .nil) .nil) (.node
  (some 381) (.node (some 636) .nil .nil) .nil)))))) (.node (some 330) (.node (some 393) (.node
  (some 521) (.node (some 396) (.node (some 504) (.node (some 396) (.node (some 477) .nil .nil)
  .nil) (.node (some 42) (.node (some 131) .nil .nil) .nil)) (.node (some 288) (.node (some 463)
  (.node (some 132) .nil .nil) .nil) (.node (some 362) (.node (some 220) .nil .nil) .nil)))
  (.node (some 248) (.node (some 413) (.node (some 142) (.node (some 352) .nil .nil) .nil)
  (.node (some 446) (.node (some 688) .nil .nil) .nil)) (.node (some 122) (.node (some 338)
  (.node (some 460) .nil .nil) .nil) (.node (some 1) (.node (some 476) .nil .nil) .nil))))
  (.node (some 268) (.node (some 524) (.node (some 285) (.node (some 524) (.node (some 154) .nil
  .nil) .nil) (.node (some 318) (.node (some 560) .nil .nil) .nil)) (.node (some 416) (.node
  (some 141) (.node (some 332) .nil .nil) .nil) (.node (some 490) (.node (some 348) .nil .nil)
  .nil))) (.node (some 376) (.node (some 123) (.node (some 335) (.node (some 480) .nil .nil)
  .nil) (.node (some 234) (.node (some 92) .nil .nil) .nil)) (.node (some 268) (.node (some 466)
  (.node (some 1) .nil .nil) .nil) (.node (some 349) (.node (some 604) .nil .nil) .nil)))))
  (.node (some 457) (.node (some 134) (.node (some 460) (.node (some 1) (.node (some 460) (.node
  (some 123) .nil .nil) .nil) (.node (some 254) (.node (some 1) .nil .nil) .nil)) (.node (some
  352) (.node (some 538) (.node (some 268) .nil .nil) .nil) (.node (some 426) (.node (some 284)
  .nil .nil) .nil))) (.node (some 312) (.node (some 477) (.node (some 271) (.node (some 416)
  .nil .nil) .nil) (.node (some 510) (.node (some 28) .nil .nil) .nil)) (.node (some 132) (.node
  (some 402) (.node (some 524) .nil .nil) .nil) (.node (some 285) (.node (some 540) .nil .nil)
  .nil)))) (.node (some 332) (.node (some 36) (.node (some 349) (.node (some 1) (.node (some
  288) .nil .nil) .nil) (.node (some 382) (.node (some 624) .nil .nil) .nil)) (.node (some 480)
  (.node (some 274) (.node (some 396) .nil .nil) .nil) (.node (some 1) (.node (some 412) .nil
  .nil) .nil))) (.node (some 440) (.node (some 154) (.node (some 399) (.node (some 122) .nil
  .nil) .nil) (.node (some 298) (.node (some 156) .nil .nil) .nil)) (.node (some 332) (.node
  (some 697) (.node (some 67) .nil .nil) .nil) (.node (some 413) (.node (some 668) .nil .nil)
  .nil)))))))) (.node (some 241) (.node (some 257) (.node (some 289) (.node (some 353) (.node
  (some 481) (.node (some 356) (.node (some 464) (.node (some 356) (.node (some 438) .nil .nil)
  (.node (some 692) .nil .nil)) (.node (some 110) (.node (some 91) .nil .nil) .nil)) (.node
  (some 248) (.node (some 423) (.node (some 159) .nil .nil) .nil) (.node (some 322) (.node (some
  180) .nil .nil) .nil))) (.node (some 136) (.node (some 373) (.node (some 0) (.node (some 312)
  .nil .nil) .nil) (.node (some 406) (.node (some 648) .nil .nil) .nil)) (.node (some 504)
  (.node (some 298) (.node (some 420) .nil .nil) .nil) (.node (some 46) (.node (some 436) .nil
  .nil) .nil)))) (.node (some 0) (.node (some 484) (.node (some 245) (.node (some 484) (.node
  (some 161) .nil .nil) .nil) (.node (some 278) (.node (some 24) .nil .nil) .nil)) (.node (some
  376) (.node (some 111) (.node (some 292) .nil .nil) .nil) (.node (some 450) (.node (some 308)
  .nil .nil) .nil))) (.node (some 336) (.node (some 501) (.node (some 295) (.node (some 440)
  .nil .nil) .nil) (.node (some 533) (.node (some 52) .nil .nil) .nil)) (.node (some 156) (.node
  (some 426) (.node (some 1) .nil .nil) .nil) (.node (some 309) (.node (some 564) .nil .nil)
  .nil))))) (.node (some 417) (.node (some 127) (.node (some 420) (.node (some 527) (.node (some
  420) (.node (some 501) .nil .nil) .nil) (.node (some 142) (.node (some 155) .nil .nil) .nil))
  (.node (some 312) (.node (some 487) (.node (some 156) .nil .nil) .nil) (.node (some 386)
  (.node (some 244) .nil .nil) .nil))) (.node (some 272) (.node (some 438) (.node (some 1)
  (.node (some 376) .nil .nil) .nil) (.node (some 470) (.node (some 43) .nil .nil) .nil)) (.node
  (some 159) (.node (some 362) (.node (some 484) .nil .nil) .nil) (.node (some 245) (.node (some
  500) .nil .nil) .nil)))) (.node (some 292) (.node (some 126) (.node (some 309) (.node (some 1)
  (.node (some 248) .nil .nil) .nil) (.node (some 343) (.node (some 584) .nil .nil) .nil))
  (.node (some 440) (.node (some 234) (.node (some 356) .nil .nil) .nil) (.node (some 514)
  (.node (some 372) .nil .nil) .nil))) (.node (some 400) (.node (some 161) (.node (some 359)
  (.node (some 504) .nil .nil) .nil) (.node (some 258) (.node (some 116) .nil .nil) .nil))
  (.node (some 292) (.node (some 490) (.node (some 1) .nil .nil) .nil) (.node (some 373) (.node
  (some 628) .nil .nil) .nil)))))) (.node (some 321) (.node (some 385) (.node (some 513) (.node
  (some 388) (.node (some 496) (.node (some 388) (.node (some 469) .nil .nil) .nil) (.node (some
  34) (.node (some 112) .nil .nil) .nil)) (.node (some 280) (.node (some 455) (.node (some 0)
  .nil .nil) .nil) (.node (some 354) (.node (some 212) .nil .nil) .nil))) (.node (some 240)
  (.node (some 406) (.node (some 134) (.node (some 344) .nil .nil) .nil) (.node (some 438)
  (.node (some 680) .nil .nil) .nil)) (.node (some 1) (.node (some 330) (.node (some 452) .nil
  .nil) .nil) (.node (some 46) (.node (some 468) .nil .nil) .nil)))) (.node (some 260) (.node
  (some 516) (.node (some 277) (.node (some 516) (.node (some 146) .nil .nil) .nil) (.node (some
  310) (.node (some 552) .nil .nil) .nil)) (.node (some 408) (.node (some 132) (.node (some 324)
  .nil .nil) .nil) (.node (some 482) (.node (some 340) .nil .nil) .nil))) (.node (some 368)
  (.node (some 1) (.node (some 327) (.node (some 472) .nil .nil) .nil) (.node (some 1) (.node
  (some 84) .nil .nil) .nil)) (.node (some 260) (.node (some 458) (.node (some 42) .nil .nil)
  .nil) (.node (some 341) (.node (some 596) .nil .nil) .nil))))) (.node (some 449) (.node (some
  1) (.node (some 452) (.node (some 44) (.node (some 452) (.node (some 1) .nil .nil) .nil)
  (.node (some 246) (.node (some 153) .nil .nil) .nil)) (.node (some 344) (.node (some 519)
  (.node (some 260) .nil .nil) .nil) (.node (some 418) (.node (some 276) .nil .nil) .nil)))
  (.node (some 304) (.node (some 469) (.node (some 263) (.node (some 408) .nil .nil) .nil)
  (.node (some 503) (.node (some 20) .nil .nil) .nil)) (.node (some 0) (.node (some 394) (.node
  (some 516) .nil .nil) .nil) (.node (some 277) (.node (some 532) .nil .nil) .nil)))) (.node
  (some 324) (.node (some 1) (.node (some 341) (.node (some 122) (.node (some 280) .nil .nil)
  .nil) (.node (some 374) (.node (some 616) .nil .nil) .nil)) (.node (some 472) (.node (some
  266) (.node (some 388) .nil .nil) .nil) (.node (some 42) (.node (some 404) .nil .nil) .nil)))
  (.node (some 432) (.node (some 146) (.node (some 391) (.node (some 1) .nil .nil) .nil) (.node
  (some 290) (.node (some 148) .nil .nil) .nil)) (.node (some 324) (.node (some 522) (.node
  (some 59) .nil .nil) .nil) (.node (some 406) (.node (some 660) .nil .nil) .nil))))))) (.node
  (some 273) (.node (some 305) (.node (some 369) (.node (some 497) (.node (some 372) (.node
  (some 480) (.node (some 372) (.node (some 453) .nil .nil) .nil) (.node (some 161) (.node (some
  40) .nil .nil) .nil)) (.node (some 264) (.node (some 439) (.node (some 1) .nil .nil) .nil)
  (.node (some 338) (.node (some 196) .nil .nil) .nil))) (.node (some 152) (.node (some 389)
  (.node (some 39) (.node (some 328) .nil .nil) .nil) (.node (some 422) (.node (some 665) .nil
  .nil) .nil)) (.node (some 520) (.node (some 314) (.node (some 436) .nil .nil) .nil) (.node
  (some 697) (.node (some 452) .nil .nil) .nil)))) (.node (some 244) (.node (some 500) (.node
  (some 261) (.node (some 500) (.node (some 130) .nil .nil) .nil) (.node (some 294) (.node (some
  18) .nil .nil) .nil)) (.node (some 392) (.node (some 163) (.node (some 308) .nil .nil) .nil)
  (.node (some 466) (.node (some 324) .nil .nil) .nil))) (.node (some 352) (.node (some 517)
  (.node (some 311) (.node (some 456) .nil .nil) .nil) (.node (some 34) (.node (some 68) .nil
  .nil) .nil)) (.node (some 244) (.node (some 442) (.node (some 697) .nil .nil) .nil) (.node
  (some 325) (.node (some 580) .nil .nil) .nil))))) (.node (some 433) (.node (some 1) (.node
  (some 436) (.node (some 1) (.node (some 436) (.node (some 517) .nil .nil) .nil) (.node (some
  0) (.node (some 137) .nil .nil) .nil)) (.node (some 328) (.node (some 503) (.node (some 244)
  .nil .nil) .nil) (.node (some 402) (.node (some 260) .nil .nil) .nil))) (.node (some 288)
  (.node (some 453) (.node (some 247) (.node (some 392) .nil .nil) .nil) (.node (some 486)
  (.node (some 4) .nil .nil) .nil)) (.node (some 1) (.node (some 378) (.node (some 500) .nil
  .nil) .nil) (.node (some 261) (.node (some 516) .nil .nil) .nil)))) (.node (some 308) (.node
  (some 1) (.node (some 325) (.node (some 0) (.node (some 264) .nil .nil) .nil) (.node (some
  359) (.node (some 600) .nil .nil) .nil)) (.node (some 456) (.node (some 250) (.node (some 372)
  .nil .nil) .nil) (.node (some 697) (.node (some 388) .nil .nil) .nil))) (.node (some 416)
  (.node (some 130) (.node (some 375) (.node (some 520) .nil .nil) .nil) (.node (some 274)
  (.node (some 132) .nil .nil) .nil)) (.node (some 308) (.node (some 506) (.node (some 0) .nil
  .nil) .nil) (.node (some 389) (.node (some 644) .nil .nil) .nil)))))) (.node (some 337) (.node
  (some 401) (.node (some 540) (.node (some 404) (.node (some 512) (.node (some 404) (.node
  (some 485) .nil .nil) .nil) (.node (some 1) (.node (some 139) .nil .nil) .nil)) (.node (some
  296) (.node (some 471) (.node (some 141) .nil .nil) .nil) (.node (some 370) (.node (some 228)
  .nil .nil) .nil))) (.node (some 256) (.node (some 421) (.node (some 150) (.node (some 360)
  .nil .nil) .nil) (.node (some 454) (.node (some 696) .nil .nil) .nil)) (.node (some 1) (.node
  (some 346) (.node (some 468) .nil .nil) .nil) (.node (some 1) (.node (some 484) .nil .nil)
  .nil)))) (.node (some 276) (.node (some 1) (.node (some 293) (.node (some 531) (.node (some 1)
  .nil .nil) .nil) (.node (some 326) (.node (some 568) .nil .nil) .nil)) (.node (some 424)
  (.node (some 148) (.node (some 340) .nil .nil) .nil) (.node (some 498) (.node (some 356) .nil
  .nil) .nil))) (.node (some 384) (.node (some 109) (.node (some 343) (.node (some 488) .nil
  .nil) .nil) (.node (some 242) (.node (some 100) .nil .nil) .nil)) (.node (some 276) (.node
  (some 474) (.node (some 37) .nil .nil) .nil) (.node (some 357) (.node (some 612) .nil .nil)
  .nil))))) (.node (some 465) (.node (some 142) (.node (some 468) (.node (some 1) (.node (some
  468) (.node (some 109) .nil .nil) .nil) (.node (some 262) (.node (some 1) .nil .nil) .nil))
  (.node (some 360) (.node (some 117) (.node (some 276) .nil .nil) .nil) (.node (some 434)
  (.node (some 292) .nil .nil) .nil))) (.node (some 320) (.node (some 485) (.node (some 279)
  (.node (some 424) .nil .nil) .nil) (.node (some 518) (.node (some 36) .nil .nil) .nil)) (.node
  (some 141) (.node (some 410) (.node (some 531) .nil .nil) .nil) (.node (some 293) (.node (some
  548) .nil .nil) .nil)))) (.node (some 340) (.node (some 44) (.node (some 357) (.node (some 0)
  (.node (some 296) .nil .nil) .nil) (.node (some 390) (.node (some 632) .nil .nil) .nil))
  (.node (some 488) (.node (some 282) (.node (some 404) .nil .nil) .nil) (.node (some 697)
  (.node (some 420) .nil .nil) .nil))) (.node (some 448) (.node (some 1) (.node (some 407)
  (.node (some 1) .nil .nil) .nil) (.node (some 316) (.node (some 164) .nil .nil) .nil)) (.node
  (some 340) (.node (some 116) (.node (some 75) .nil .nil) .nil) (.node (some 421) (.node (some
  676) .nil .nil) .nil)))))))))) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some
  247) (.node (some 279) (.node (some 343) (.node (some 471) (.node (some 346) (.node (some 454)
  (.node (some 346) (.node (some 427) .nil .nil) (.node (some 682) .nil .nil)) (.node (some 122)
  (.node (some 81) .nil .nil) .nil)) (.node (some 238) (.node (some 413) (.node (some 114) .nil
  .nil) .nil) (.node (some 312) (.node (some 170) .nil .nil) .nil))) (.node (some 1) (.node
  (some 364) (.node (some 158) (.node (some 316) .nil .nil) .nil) (.node (some 396) (.node (some
  638) .nil .nil) .nil)) (.node (some 494) (.node (some 288) (.node (some 410) .nil .nil) .nil)
  (.node (some 36) (.node (some 426) .nil .nil) .nil)))) (.node (some 148) (.node (some 474)
  (.node (some 235) (.node (some 474) (.node (some 697) .nil .nil) .nil) (.node (some 268)
  (.node (some 1) .nil .nil) .nil)) (.node (some 366) (.node (some 123) (.node (some 282) .nil
  .nil) .nil) (.node (some 440) (.node (some 298) .nil .nil) .nil))) (.node (some 326) (.node
  (some 491) (.node (some 285) (.node (some 430) .nil .nil) .nil) (.node (some 524) (.node (some
  42) .nil .nil) .nil)) (.node (some 146) (.node (some 416) (.node (some 537) .nil .nil) .nil)
  (.node (some 299) (.node (some 554) .nil .nil) .nil))))) (.node (some 407) (.node (some 117)
  (.node (some 410) (.node (some 518) (.node (some 410) (.node (some 491) .nil .nil) .nil)
  (.node (some 132) (.node (some 145) .nil .nil) .nil)) (.node (some 316) (.node (some 477)
  (.node (some 146) .nil .nil) .nil) (.node (some 376) (.node (some 234) .nil .nil) .nil)))
  (.node (some 262) (.node (some 427) (.node (some 156) (.node (some 366) .nil .nil) .nil)
  (.node (some 460) (.node (some 33) .nil .nil) .nil)) (.node (some 114) (.node (some 352)
  (.node (some 474) .nil .nil) .nil) (.node (some 235) (.node (some 490) .nil .nil) .nil))))
  (.node (some 282) (.node (some 116) (.node (some 299) (.node (some 537) (.node (some 238) .nil
  .nil) .nil) (.node (some 332) (.node (some 574) .nil .nil) .nil)) (.node (some 430) (.node
  (some 154) (.node (some 346) .nil .nil) .nil) (.node (some 504) (.node (some 362) .nil .nil)
  .nil))) (.node (some 390) (.node (some 697) (.node (some 349) (.node (some 494) .nil .nil)
  .nil) (.node (some 248) (.node (some 106) .nil .nil) .nil)) (.node (some 282) (.node (some
  480) (.node (some 43) .nil .nil) .nil) (.node (some 364) (.node (some 618) .nil .nil)
  .nil)))))) (.node (some 311) (.node (some 375) (.node (some 503) (.node (some 378) (.node
  (some 486) (.node (some 378) (.node (some 459) .nil .nil) .nil) (.node (some 697) (.node (some
  46) .nil .nil) .nil)) (.node (some 270) (.node (some 445) (.node (some 38) .nil .nil) .nil)
  (.node (some 344) (.node (some 202) .nil .nil) .nil))) (.node (some 0) (.node (some 395)
  (.node (some 45) (.node (some 334) .nil .nil) .nil) (.node (some 428) (.node (some 670) .nil
  .nil) .nil)) (.node (some 537) (.node (some 320) (.node (some 442) .nil .nil) .nil) (.node
  (some 36) (.node (some 458) .nil .nil) .nil)))) (.node (some 250) (.node (some 506) (.node
  (some 267) (.node (some 506) (.node (some 136) .nil .nil) .nil) (.node (some 300) (.node (some
  542) .nil .nil) .nil)) (.node (some 398) (.node (some 1) (.node (some 314) .nil .nil) .nil)
  (.node (some 472) (.node (some 330) .nil .nil) .nil))) (.node (some 359) (.node (some 523)
  (.node (some 317) (.node (some 463) .nil .nil) .nil) (.node (some 40) (.node (some 74) .nil
  .nil) .nil)) (.node (some 250) (.node (some 448) (.node (some 1) .nil .nil) .nil) (.node (some
  331) (.node (some 586) .nil .nil) .nil))))) (.node (some 439) (.node (some 163) (.node (some
  442) (.node (some 34) (.node (some 442) (.node (some 523) .nil .nil) .nil) (.node (some 236)
  (.node (some 143) .nil .nil) .nil)) (.node (some 334) (.node (some 509) (.node (some 250) .nil
  .nil) .nil) (.node (some 408) (.node (some 266) .nil .nil) .nil))) (.node (some 294) (.node
  (some 459) (.node (some 253) (.node (some 398) .nil .nil) .nil) (.node (some 492) (.node (some
  10) .nil .nil) .nil)) (.node (some 38) (.node (some 384) (.node (some 506) .nil .nil) .nil)
  (.node (some 267) (.node (some 522) .nil .nil) .nil)))) (.node (some 314) (.node (some 161)
  (.node (some 331) (.node (some 1) (.node (some 270) .nil .nil) .nil) (.node (some 364) (.node
  (some 606) .nil .nil) .nil)) (.node (some 463) (.node (some 256) (.node (some 378) .nil .nil)
  .nil) (.node (some 1) (.node (some 394) .nil .nil) .nil))) (.node (some 422) (.node (some 136)
  (.node (some 381) (.node (some 537) .nil .nil) .nil) (.node (some 280) (.node (some 138) .nil
  .nil) .nil)) (.node (some 314) (.node (some 512) (.node (some 49) .nil .nil) .nil) (.node
  (some 395) (.node (some 651) .nil .nil) .nil))))))) (.node (some 263) (.node (some 295) (.node
  (some 359) (.node (some 487) (.node (some 362) (.node (some 470) (.node (some 362) (.node
  (some 443) .nil .nil) .nil) (.node (some 0) (.node (some 1) .nil .nil) .nil)) (.node (some
  254) (.node (some 429) (.node (some 165) .nil .nil) .nil) (.node (some 328) (.node (some 186)
  .nil .nil) .nil))) (.node (some 142) (.node (some 379) (.node (some 1) (.node (some 318) .nil
  .nil) .nil) (.node (some 412) (.node (some 654) .nil .nil) .nil)) (.node (some 510) (.node
  (some 304) (.node (some 426) .nil .nil) .nil) (.node (some 22) (.node (some 442) .nil .nil)
  .nil)))) (.node (some 234) (.node (some 490) (.node (some 251) (.node (some 490) (.node (some
  697) .nil .nil) .nil) (.node (some 284) (.node (some 30) .nil .nil) .nil)) (.node (some 382)
  (.node (some 1) (.node (some 298) .nil .nil) .nil) (.node (some 456) (.node (some 314) .nil
  .nil) .nil))) (.node (some 343) (.node (some 507) (.node (some 301) (.node (some 446) .nil
  .nil) .nil) (.node (some 539) (.node (some 58) .nil .nil) .nil)) (.node (some 234) (.node
  (some 432) (.node (some 37) .nil .nil) .nil) (.node (some 315) (.node (some 570) .nil .nil)
  .nil))))) (.node (some 423) (.node (some 111) (.node (some 426) (.node (some 533) (.node (some
  426) (.node (some 507) .nil .nil) .nil) (.node (some 148) (.node (some 1) .nil .nil) .nil))
  (.node (some 318) (.node (some 493) (.node (some 234) .nil .nil) .nil) (.node (some 392)
  (.node (some 250) .nil .nil) .nil))) (.node (some 278) (.node (some 443) (.node (some 237)
  (.node (some 382) .nil .nil) .nil) (.node (some 476) (.node (some 1) .nil .nil) .nil)) (.node
  (some 165) (.node (some 368) (.node (some 490) .nil .nil) .nil) (.node (some 251) (.node (some
  506) .nil .nil) .nil)))) (.node (some 298) (.node (some 110) (.node (some 315) (.node (some
  38) (.node (some 254) .nil .nil) .nil) (.node (some 348) (.node (some 590) .nil .nil) .nil))
  (.node (some 446) (.node (some 240) (.node (some 362) .nil .nil) .nil) (.node (some 520)
  (.node (some 378) .nil .nil) .nil))) (.node (some 406) (.node (some 697) (.node (some 365)
  (.node (some 510) .nil .nil) .nil) (.node (some 264) (.node (some 122) .nil .nil) .nil))
  (.node (some 298) (.node (some 496) (.node (some 38) .nil .nil) .nil) (.node (some 379) (.node
  (some 634) .nil .nil) .nil)))))) (.node (some 327) (.node (some 391) (.node (some 519) (.node
  (some 394) (.node (some 503) (.node (some 394) (.node (some 475) .nil .nil) .nil) (.node (some
  40) (.node (some 129) .nil .nil) .nil)) (.node (some 286) (.node (some 461) (.node (some 130)
  .nil .nil) .nil) (.node (some 360) (.node (some 218) .nil .nil) .nil))) (.node (some 246)
  (.node (some 411) (.node (some 141) (.node (some 350) .nil .nil) .nil) (.node (some 444)
  (.node (some 686) .nil .nil) .nil)) (.node (some 120) (.node (some 336) (.node (some 458) .nil
  .nil) .nil) (.node (some 1) (.node (some 474) .nil .nil) .nil)))) (.node (some 266) (.node
  (some 522) (.node (some 283) (.node (some 522) (.node (some 152) .nil .nil) .nil) (.node (some
  316) (.node (some 558) .nil .nil) .nil)) (.node (some 414) (.node (some 138) (.node (some 330)
  .nil .nil) .nil) (.node (some 488) (.node (some 346) .nil .nil) .nil))) (.node (some 374)
  (.node (some 121) (.node (some 333) (.node (some 478) .nil .nil) .nil) (.node (some 1) (.node
  (some 90) .nil .nil) .nil)) (.node (some 266) (.node (some 464) (.node (some 0) .nil .nil)
  .nil) (.node (some 347) (.node (some 602) .nil .nil) .nil))))) (.node (some 455) (.node (some
  132) (.node (some 458) (.node (some 1) (.node (some 458) (.node (some 121) .nil .nil) .nil)
  (.node (some 252) (.node (some 1) .nil .nil) .nil)) (.node (some 350) (.node (some 524) (.node
  (some 266) .nil .nil) .nil) (.node (some 424) (.node (some 282) .nil .nil) .nil))) (.node
  (some 310) (.node (some 475) (.node (some 269) (.node (some 414) .nil .nil) .nil) (.node (some
  508) (.node (some 26) .nil .nil) .nil)) (.node (some 130) (.node (some 400) (.node (some 522)
  .nil .nil) .nil) (.node (some 283) (.node (some 538) .nil .nil) .nil)))) (.node (some 330)
  (.node (some 34) (.node (some 347) (.node (some 697) (.node (some 286) .nil .nil) .nil) (.node
  (some 380) (.node (some 622) .nil .nil) .nil)) (.node (some 478) (.node (some 272) (.node
  (some 394) .nil .nil) .nil) (.node (some 0) (.node (some 410) .nil .nil) .nil))) (.node (some
  438) (.node (some 152) (.node (some 397) (.node (some 120) .nil .nil) .nil) (.node (some 296)
  (.node (some 154) .nil .nil) .nil)) (.node (some 330) (.node (some 539) (.node (some 65) .nil
  .nil) .nil) (.node (some 411) (.node (some 666) .nil .nil) .nil)))))))) (.node (some 239)
  (.node (some 255) (.node (some 287) (.node (some 351) (.node (some 479) (.node (some 354)
  (.node (some 463) (.node (some 354) (.node (some 435) .nil .nil) (.node (some 690) .nil .nil))
  (.node (some 1) (.node (some 90) .nil .nil) .nil)) (.node (some 246) (.node (some 421) (.node
  (some 1) .nil .nil) .nil) (.node (some 320) (.node (some 179) .nil .nil) .nil))) (.node (some
  134) (.node (some 371) (.node (some 166) (.node (some 310) .nil .nil) .nil) (.node (some 404)
  (.node (some 646) .nil .nil) .nil)) (.node (some 503) (.node (some 296) (.node (some 418) .nil
  .nil) .nil) (.node (some 44) (.node (some 434) .nil .nil) .nil)))) (.node (some 156) (.node
  (some 482) (.node (some 243) (.node (some 482) (.node (some 159) .nil .nil) .nil) (.node (some
  276) (.node (some 22) .nil .nil) .nil)) (.node (some 374) (.node (some 109) (.node (some 290)
  .nil .nil) .nil) (.node (some 448) (.node (some 316) .nil .nil) .nil))) (.node (some 334)
  (.node (some 499) (.node (some 293) (.node (some 438) .nil .nil) .nil) (.node (some 531)
  (.node (some 50) .nil .nil) .nil)) (.node (some 154) (.node (some 424) (.node (some 1) .nil
  .nil) .nil) (.node (some 307) (.node (some 562) .nil .nil) .nil))))) (.node (some 415) (.node
  (some 125) (.node (some 418) (.node (some 525) (.node (some 418) (.node (some 499) .nil .nil)
  .nil) (.node (some 141) (.node (some 153) .nil .nil) .nil)) (.node (some 310) (.node (some
  485) (.node (some 154) .nil .nil) .nil) (.node (some 384) (.node (some 242) .nil .nil) .nil)))
  (.node (some 270) (.node (some 435) (.node (some 1) (.node (some 374) .nil .nil) .nil) (.node
  (some 468) (.node (some 41) .nil .nil) .nil)) (.node (some 1) (.node (some 360) (.node (some
  482) .nil .nil) .nil) (.node (some 243) (.node (some 498) .nil .nil) .nil)))) (.node (some
  290) (.node (some 124) (.node (some 307) (.node (some 1) (.node (some 246) .nil .nil) .nil)
  (.node (some 340) (.node (some 582) .nil .nil) .nil)) (.node (some 438) (.node (some 1) (.node
  (some 354) .nil .nil) .nil) (.node (some 512) (.node (some 370) .nil .nil) .nil))) (.node
  (some 398) (.node (some 159) (.node (some 357) (.node (some 503) .nil .nil) .nil) (.node (some
  256) (.node (some 114) .nil .nil) .nil)) (.node (some 290) (.node (some 488) (.node (some 1)
  .nil .nil) .nil) (.node (some 371) (.node (some 626) .nil .nil) .nil)))))) (.node (some 319)
  (.node (some 383) (.node (some 511) (.node (some 386) (.node (some 494) (.node (some 386)
  (.node (some 467) .nil .nil) .nil) (.node (some 1) (.node (some 110) .nil .nil) .nil)) (.node
  (some 278) (.node (some 453) (.node (some 46) .nil .nil) .nil) (.node (some 352) (.node (some
  210) .nil .nil) .nil))) (.node (some 238) (.node (some 403) (.node (some 132) (.node (some
  343) .nil .nil) .nil) (.node (some 436) (.node (some 678) .nil .nil) .nil)) (.node (some 1)
  (.node (some 328) (.node (some 450) .nil .nil) .nil) (.node (some 44) (.node (some 466) .nil
  .nil) .nil)))) (.node (some 258) (.node (some 514) (.node (some 275) (.node (some 514) (.node
  (some 144) .nil .nil) .nil) (.node (some 308) (.node (some 550) .nil .nil) .nil)) (.node (some
  406) (.node (some 130) (.node (some 322) .nil .nil) .nil) (.node (some 480) (.node (some 338)
  .nil .nil) .nil))) (.node (some 366) (.node (some 0) (.node (some 325) (.node (some 470) .nil
  .nil) .nil) (.node (some 0) (.node (some 82) .nil .nil) .nil)) (.node (some 258) (.node (some
  456) (.node (some 40) .nil .nil) .nil) (.node (some 339) (.node (some 594) .nil .nil)
  .nil))))) (.node (some 447) (.node (some 1) (.node (some 450) (.node (some 42) (.node (some
  450) (.node (some 0) .nil .nil) .nil) (.node (some 244) (.node (some 151) .nil .nil) .nil))
  (.node (some 343) (.node (some 517) (.node (some 258) .nil .nil) .nil) (.node (some 416)
  (.node (some 274) .nil .nil) .nil))) (.node (some 316) (.node (some 467) (.node (some 261)
  (.node (some 406) .nil .nil) .nil) (.node (some 500) (.node (some 18) .nil .nil) .nil)) (.node
  (some 46) (.node (some 392) (.node (some 514) .nil .nil) .nil) (.node (some 275) (.node (some
  530) .nil .nil) .nil)))) (.node (some 322) (.node (some 1) (.node (some 339) (.node (some 120)
  (.node (some 278) .nil .nil) .nil) (.node (some 372) (.node (some 615) .nil .nil) .nil))
  (.node (some 470) (.node (some 264) (.node (some 386) .nil .nil) .nil) (.node (some 40) (.node
  (some 402) .nil .nil) .nil))) (.node (some 430) (.node (some 144) (.node (some 389) (.node
  (some 1) .nil .nil) .nil) (.node (some 288) (.node (some 146) .nil .nil) .nil)) (.node (some
  322) (.node (some 520) (.node (some 57) .nil .nil) .nil) (.node (some 403) (.node (some 658)
  .nil .nil) .nil))))))) (.node (some 271) (.node (some 303) (.node (some 367) (.node (some 495)
  (.node (some 370) (.node (some 478) (.node (some 370) (.node (some 451) .nil .nil) .nil)
  (.node (some 159) (.node (some 38) .nil .nil) .nil)) (.node (some 262) (.node (some 438)
  (.node (some 1) .nil .nil) .nil) (.node (some 336) (.node (some 194) .nil .nil) .nil))) (.node
  (some 150) (.node (some 387) (.node (some 37) (.node (some 326) .nil .nil) .nil) (.node (some
  420) (.node (some 662) .nil .nil) .nil)) (.node (some 518) (.node (some 312) (.node (some 434)
  .nil .nil) .nil) (.node (some 30) (.node (some 450) .nil .nil) .nil)))) (.node (some 242)
  (.node (some 498) (.node (some 259) (.node (some 498) (.node (some 1) .nil .nil) .nil) (.node
  (some 292) (.node (some 16) .nil .nil) .nil)) (.node (some 390) (.node (some 161) (.node (some
  316) .nil .nil) .nil) (.node (some 464) (.node (some 322) .nil .nil) .nil))) (.node (some 350)
  (.node (some 515) (.node (some 309) (.node (some 454) .nil .nil) .nil) (.node (some 1) (.node
  (some 66) .nil .nil) .nil)) (.node (some 242) (.node (some 440) (.node (some 45) .nil .nil)
  .nil) (.node (some 323) (.node (some 578) .nil .nil) .nil))))) (.node (some 431) (.node (some
  1) (.node (some 434) (.node (some 697) (.node (some 434) (.node (some 515) .nil .nil) .nil)
  (.node (some 156) (.node (some 135) .nil .nil) .nil)) (.node (some 326) (.node (some 501)
  (.node (some 242) .nil .nil) .nil) (.node (some 400) (.node (some 258) .nil .nil) .nil)))
  (.node (some 286) (.node (some 451) (.node (some 245) (.node (some 390) .nil .nil) .nil)
  (.node (some 484) (.node (some 2) .nil .nil) .nil)) (.node (some 1) (.node (some 376) (.node
  (some 498) .nil .nil) .nil) (.node (some 259) (.node (some 514) .nil .nil) .nil)))) (.node
  (some 316) (.node (some 1) (.node (some 323) (.node (some 46) (.node (some 262) .nil .nil)
  .nil) (.node (some 356) (.node (some 598) .nil .nil) .nil)) (.node (some 454) (.node (some
  248) (.node (some 370) .nil .nil) .nil) (.node (some 539) (.node (some 386) .nil .nil) .nil)))
  (.node (some 414) (.node (some 1) (.node (some 373) (.node (some 518) .nil .nil) .nil) (.node
  (some 272) (.node (some 130) .nil .nil) .nil)) (.node (some 316) (.node (some 504) (.node
  (some 46) .nil .nil) .nil) (.node (some 387) (.node (some 642) .nil .nil) .nil)))))) (.node
  (some 335) (.node (some 399) (.node (some 538) (.node (some 402) (.node (some 510) (.node
  (some 402) (.node (some 483) .nil .nil) .nil) (.node (some 0) (.node (some 137) .nil .nil)
  .nil)) (.node (some 294) (.node (some 469) (.node (some 138) .nil .nil) .nil) (.node (some
  368) (.node (some 226) .nil .nil) .nil))) (.node (some 254) (.node (some 419) (.node (some
  148) (.node (some 359) .nil .nil) .nil) (.node (some 452) (.node (some 694) .nil .nil) .nil))
  (.node (some 697) (.node (some 344) (.node (some 466) .nil .nil) .nil) (.node (some 1) (.node
  (some 482) .nil .nil) .nil)))) (.node (some 274) (.node (some 697) (.node (some 291) (.node
  (some 529) (.node (some 1) .nil .nil) .nil) (.node (some 324) (.node (some 566) .nil .nil)
  .nil)) (.node (some 422) (.node (some 146) (.node (some 338) .nil .nil) .nil) (.node (some
  496) (.node (some 354) .nil .nil) .nil))) (.node (some 382) (.node (some 0) (.node (some 341)
  (.node (some 486) .nil .nil) .nil) (.node (some 240) (.node (some 98) .nil .nil) .nil)) (.node
  (some 274) (.node (some 472) (.node (some 35) .nil .nil) .nil) (.node (some 355) (.node (some
  610) .nil .nil) .nil))))) (.node (some 463) (.node (some 141) (.node (some 466) (.node (some
  1) (.node (some 466) (.node (some 0) .nil .nil) .nil) (.node (some 260) (.node (some 1) .nil
  .nil) .nil)) (.node (some 359) (.node (some 1) (.node (some 274) .nil .nil) .nil) (.node (some
  432) (.node (some 290) .nil .nil) .nil))) (.node (some 318) (.node (some 483) (.node (some
  277) (.node (some 422) .nil .nil) .nil) (.node (some 516) (.node (some 34) .nil .nil) .nil))
  (.node (some 138) (.node (some 408) (.node (some 529) .nil .nil) .nil) (.node (some 291)
  (.node (some 546) .nil .nil) .nil)))) (.node (some 338) (.node (some 42) (.node (some 355)
  (.node (some 114) (.node (some 294) .nil .nil) .nil) (.node (some 388) (.node (some 630) .nil
  .nil) .nil)) (.node (some 486) (.node (some 280) (.node (some 402) .nil .nil) .nil) (.node
  (some 17) (.node (some 418) .nil .nil) .nil))) (.node (some 446) (.node (some 1) (.node (some
  406) (.node (some 697) .nil .nil) .nil) (.node (some 304) (.node (some 162) .nil .nil) .nil))
  (.node (some 338) (.node (some 1) (.node (some 74) .nil .nil) .nil) (.node (some 419) (.node
  (some 674) .nil .nil) .nil))))))))) (.node (some 1) (.node (some 235) (.node (some 251) (.node
  (some 283) (.node (some 347) (.node (some 475) (.node (some 350) (.node (some 458) (.node
  (some 350) (.node (some 431) .nil .nil) (.node (some 686) .nil .nil)) (.node (some 126) (.node
  (some 85) .nil .nil) .nil)) (.node (some 242) (.node (some 417) (.node (some 1) .nil .nil)
  .nil) (.node (some 316) (.node (some 174) .nil .nil) .nil))) (.node (some 130) (.node (some
  367) (.node (some 162) (.node (some 316) .nil .nil) .nil) (.node (some 400) (.node (some 642)
  .nil .nil) .nil)) (.node (some 498) (.node (some 292) (.node (some 414) .nil .nil) .nil)
  (.node (some 40) (.node (some 430) .nil .nil) .nil)))) (.node (some 152) (.node (some 478)
  (.node (some 239) (.node (some 478) (.node (some 1) .nil .nil) .nil) (.node (some 272) (.node
  (some 1) .nil .nil) .nil)) (.node (some 370) (.node (some 127) (.node (some 286) .nil .nil)
  .nil) (.node (some 444) (.node (some 316) .nil .nil) .nil))) (.node (some 330) (.node (some
  495) (.node (some 289) (.node (some 434) .nil .nil) .nil) (.node (some 527) (.node (some 46)
  .nil .nil) .nil)) (.node (some 150) (.node (some 420) (.node (some 697) .nil .nil) .nil)
  (.node (some 303) (.node (some 558) .nil .nil) .nil))))) (.node (some 411) (.node (some 121)
  (.node (some 414) (.node (some 522) (.node (some 414) (.node (some 495) .nil .nil) .nil)
  (.node (some 136) (.node (some 149) .nil .nil) .nil)) (.node (some 316) (.node (some 481)
  (.node (some 150) .nil .nil) .nil) (.node (some 380) (.node (some 238) .nil .nil) .nil)))
  (.node (some 266) (.node (some 431) (.node (some 1) (.node (some 370) .nil .nil) .nil) (.node
  (some 464) (.node (some 37) .nil .nil) .nil)) (.node (some 1) (.node (some 356) (.node (some
  478) .nil .nil) .nil) (.node (some 239) (.node (some 494) .nil .nil) .nil)))) (.node (some
  286) (.node (some 120) (.node (some 303) (.node (some 697) (.node (some 242) .nil .nil) .nil)
  (.node (some 336) (.node (some 578) .nil .nil) .nil)) (.node (some 434) (.node (some 0) (.node
  (some 350) .nil .nil) .nil) (.node (some 508) (.node (some 366) .nil .nil) .nil))) (.node
  (some 394) (.node (some 1) (.node (some 353) (.node (some 498) .nil .nil) .nil) (.node (some
  252) (.node (some 110) .nil .nil) .nil)) (.node (some 286) (.node (some 484) (.node (some 697)
  .nil .nil) .nil) (.node (some 367) (.node (some 622) .nil .nil) .nil)))))) (.node (some 315)
  (.node (some 379) (.node (some 507) (.node (some 382) (.node (some 490) (.node (some 382)
  (.node (some 463) .nil .nil) .nil) (.node (some 1) (.node (some 1) .nil .nil) .nil)) (.node
  (some 274) (.node (some 449) (.node (some 42) .nil .nil) .nil) (.node (some 348) (.node (some
  206) .nil .nil) .nil))) (.node (some 234) (.node (some 399) (.node (some 1) (.node (some 338)
  .nil .nil) .nil) (.node (some 432) (.node (some 674) .nil .nil) .nil)) (.node (some 697)
  (.node (some 324) (.node (some 446) .nil .nil) .nil) (.node (some 40) (.node (some 463) .nil
  .nil) .nil)))) (.node (some 254) (.node (some 510) (.node (some 271) (.node (some 510) (.node
  (some 141) .nil .nil) .nil) (.node (some 304) (.node (some 546) .nil .nil) .nil)) (.node (some
  402) (.node (some 1) (.node (some 318) .nil .nil) .nil) (.node (some 476) (.node (some 334)
  .nil .nil) .nil))) (.node (some 362) (.node (some 538) (.node (some 321) (.node (some 466)
  .nil .nil) .nil) (.node (some 44) (.node (some 78) .nil .nil) .nil)) (.node (some 254) (.node
  (some 452) (.node (some 36) .nil .nil) .nil) (.node (some 335) (.node (some 590) .nil .nil)
  .nil))))) (.node (some 443) (.node (some 697) (.node (some 446) (.node (some 38) (.node (some
  446) (.node (some 538) .nil .nil) .nil) (.node (some 240) (.node (some 147) .nil .nil) .nil))
  (.node (some 338) (.node (some 513) (.node (some 254) .nil .nil) .nil) (.node (some 412)
  (.node (some 270) .nil .nil) .nil))) (.node (some 298) (.node (some 463) (.node (some 257)
  (.node (some 402) .nil .nil) .nil) (.node (some 496) (.node (some 14) .nil .nil) .nil)) (.node
  (some 42) (.node (some 388) (.node (some 510) .nil .nil) .nil) (.node (some 271) (.node (some
  526) .nil .nil) .nil)))) (.node (some 318) (.node (some 165) (.node (some 335) (.node (some
  116) (.node (some 274) .nil .nil) .nil) (.node (some 368) (.node (some 610) .nil .nil) .nil))
  (.node (some 466) (.node (some 260) (.node (some 382) .nil .nil) .nil) (.node (some 36) (.node
  (some 398) .nil .nil) .nil))) (.node (some 426) (.node (some 141) (.node (some 385) (.node
  (some 697) .nil .nil) .nil) (.node (some 284) (.node (some 142) .nil .nil) .nil)) (.node (some
  318) (.node (some 516) (.node (some 53) .nil .nil) .nil) (.node (some 399) (.node (some 654)
  .nil .nil) .nil))))))) (.node (some 267) (.node (some 299) (.node (some 364) (.node (some 491)
  (.node (some 366) (.node (some 474) (.node (some 366) (.node (some 447) .nil .nil) .nil)
  (.node (some 1) (.node (some 34) .nil .nil) .nil)) (.node (some 258) (.node (some 433) (.node
  (some 1) .nil .nil) .nil) (.node (some 332) (.node (some 190) .nil .nil) .nil))) (.node (some
  146) (.node (some 383) (.node (some 33) (.node (some 322) .nil .nil) .nil) (.node (some 416)
  (.node (some 658) .nil .nil) .nil)) (.node (some 514) (.node (some 308) (.node (some 430) .nil
  .nil) .nil) (.node (some 26) (.node (some 446) .nil .nil) .nil)))) (.node (some 238) (.node
  (some 494) (.node (some 255) (.node (some 494) (.node (some 1) .nil .nil) .nil) (.node (some
  288) (.node (some 1) .nil .nil) .nil)) (.node (some 386) (.node (some 1) (.node (some 316)
  .nil .nil) .nil) (.node (some 460) (.node (some 318) .nil .nil) .nil))) (.node (some 346)
  (.node (some 511) (.node (some 305) (.node (some 450) .nil .nil) .nil) (.node (some 1) (.node
  (some 62) .nil .nil) .nil)) (.node (some 238) (.node (some 436) (.node (some 41) .nil .nil)
  .nil) (.node (some 319) (.node (some 574) .nil .nil) .nil))))) (.node (some 427) (.node (some
  697) (.node (some 430) (.node (some 537) (.node (some 430) (.node (some 511) .nil .nil) .nil)
  (.node (some 152) (.node (some 131) .nil .nil) .nil)) (.node (some 322) (.node (some 497)
  (.node (some 238) .nil .nil) .nil) (.node (some 396) (.node (some 254) .nil .nil) .nil)))
  (.node (some 282) (.node (some 447) (.node (some 241) (.node (some 386) .nil .nil) .nil)
  (.node (some 480) (.node (some 1) .nil .nil) .nil)) (.node (some 1) (.node (some 372) (.node
  (some 494) .nil .nil) .nil) (.node (some 255) (.node (some 510) .nil .nil) .nil)))) (.node
  (some 316) (.node (some 114) (.node (some 319) (.node (some 42) (.node (some 258) .nil .nil)
  .nil) (.node (some 352) (.node (some 594) .nil .nil) .nil)) (.node (some 450) (.node (some
  244) (.node (some 366) .nil .nil) .nil) (.node (some 524) (.node (some 382) .nil .nil) .nil)))
  (.node (some 410) (.node (some 1) (.node (some 369) (.node (some 514) .nil .nil) .nil) (.node
  (some 268) (.node (some 126) .nil .nil) .nil)) (.node (some 316) (.node (some 500) (.node
  (some 42) .nil .nil) .nil) (.node (some 383) (.node (some 638) .nil .nil) .nil)))))) (.node
  (some 331) (.node (some 395) (.node (some 523) (.node (some 398) (.node (some 506) (.node
  (some 398) (.node (some 479) .nil .nil) .nil) (.node (some 44) (.node (some 133) .nil .nil)
  .nil)) (.node (some 290) (.node (some 465) (.node (some 134) .nil .nil) .nil) (.node (some
  364) (.node (some 222) .nil .nil) .nil))) (.node (some 250) (.node (some 415) (.node (some
  144) (.node (some 354) .nil .nil) .nil) (.node (some 448) (.node (some 690) .nil .nil) .nil))
  (.node (some 124) (.node (some 340) (.node (some 463) .nil .nil) .nil) (.node (some 1) (.node
  (some 478) .nil .nil) .nil)))) (.node (some 270) (.node (some 537) (.node (some 287) (.node
  (some 525) (.node (some 156) .nil .nil) .nil) (.node (some 320) (.node (some 562) .nil .nil)
  .nil)) (.node (some 418) (.node (some 142) (.node (some 334) .nil .nil) .nil) (.node (some
  492) (.node (some 350) .nil .nil) .nil))) (.node (some 378) (.node (some 125) (.node (some
  337) (.node (some 482) .nil .nil) .nil) (.node (some 236) (.node (some 94) .nil .nil) .nil))
  (.node (some 270) (.node (some 468) (.node (some 1) .nil .nil) .nil) (.node (some 351) (.node
  (some 606) .nil .nil) .nil))))) (.node (some 459) (.node (some 136) (.node (some 463) (.node
  (some 1) (.node (some 463) (.node (some 125) .nil .nil) .nil) (.node (some 256) (.node (some
  1) .nil .nil) .nil)) (.node (some 354) (.node (some 540) (.node (some 270) .nil .nil) .nil)
  (.node (some 428) (.node (some 286) .nil .nil) .nil))) (.node (some 314) (.node (some 479)
  (.node (some 273) (.node (some 418) .nil .nil) .nil) (.node (some 512) (.node (some 30) .nil
  .nil) .nil)) (.node (some 134) (.node (some 404) (.node (some 525) .nil .nil) .nil) (.node
  (some 287) (.node (some 542) .nil .nil) .nil)))) (.node (some 334) (.node (some 38) (.node
  (some 351) (.node (some 110) (.node (some 290) .nil .nil) .nil) (.node (some 384) (.node (some
  626) .nil .nil) .nil)) (.node (some 482) (.node (some 276) (.node (some 398) .nil .nil) .nil)
  (.node (some 13) (.node (some 414) .nil .nil) .nil))) (.node (some 442) (.node (some 156)
  (.node (some 401) (.node (some 124) .nil .nil) .nil) (.node (some 300) (.node (some 158) .nil
  .nil) .nil)) (.node (some 334) (.node (some 1) (.node (some 69) .nil .nil) .nil) (.node (some
  415) (.node (some 670) .nil .nil) .nil)))))))) (.node (some 243) (.node (some 259) (.node
  (some 291) (.node (some 355) (.node (some 483) (.node (some 359) (.node (some 466) (.node
  (some 359) (.node (some 439) .nil .nil) (.node (some 694) .nil .nil)) (.node (some 112) (.node
  (some 93) .nil .nil) .nil)) (.node (some 250) (.node (some 425) (.node (some 161) .nil .nil)
  .nil) (.node (some 324) (.node (some 182) .nil .nil) .nil))) (.node (some 138) (.node (some
  375) (.node (some 1) (.node (some 314) .nil .nil) .nil) (.node (some 408) (.node (some 651)
  .nil .nil) .nil)) (.node (some 506) (.node (some 300) (.node (some 422) .nil .nil) .nil)
  (.node (some 0) (.node (some 438) .nil .nil) .nil)))) (.node (some 1) (.node (some 486) (.node
  (some 247) (.node (some 486) (.node (some 163) .nil .nil) .nil) (.node (some 280) (.node (some
  26) .nil .nil) .nil)) (.node (some 378) (.node (some 113) (.node (some 294) .nil .nil) .nil)
  (.node (some 452) (.node (some 310) .nil .nil) .nil))) (.node (some 338) (.node (some 503)
  (.node (some 297) (.node (some 442) .nil .nil) .nil) (.node (some 535) (.node (some 54) .nil
  .nil) .nil)) (.node (some 0) (.node (some 428) (.node (some 33) .nil .nil) .nil) (.node (some
  311) (.node (some 566) .nil .nil) .nil))))) (.node (some 419) (.node (some 0) (.node (some
  422) (.node (some 529) (.node (some 422) (.node (some 503) .nil .nil) .nil) (.node (some 144)
  (.node (some 697) .nil .nil) .nil)) (.node (some 314) (.node (some 489) (.node (some 0) .nil
  .nil) .nil) (.node (some 388) (.node (some 246) .nil .nil) .nil))) (.node (some 274) (.node
  (some 439) (.node (some 233) (.node (some 378) .nil .nil) .nil) (.node (some 472) (.node (some
  45) .nil .nil) .nil)) (.node (some 161) (.node (some 364) (.node (some 486) .nil .nil) .nil)
  (.node (some 247) (.node (some 503) .nil .nil) .nil)))) (.node (some 294) (.node (some 697)
  (.node (some 311) (.node (some 34) (.node (some 250) .nil .nil) .nil) (.node (some 344) (.node
  (some 586) .nil .nil) .nil)) (.node (some 442) (.node (some 236) (.node (some 359) .nil .nil)
  .nil) (.node (some 516) (.node (some 374) .nil .nil) .nil))) (.node (some 402) (.node (some
  163) (.node (some 361) (.node (some 506) .nil .nil) .nil) (.node (some 260) (.node (some 118)
  .nil .nil) .nil)) (.node (some 294) (.node (some 492) (.node (some 34) .nil .nil) .nil) (.node
  (some 375) (.node (some 630) .nil .nil) .nil)))))) (.node (some 323) (.node (some 387) (.node
  (some 515) (.node (some 390) (.node (some 498) (.node (some 390) (.node (some 471) .nil .nil)
  .nil) (.node (some 36) (.node (some 114) .nil .nil) .nil)) (.node (some 282) (.node (some 457)
  (.node (some 1) .nil .nil) .nil) (.node (some 356) (.node (some 214) .nil .nil) .nil))) (.node
  (some 242) (.node (some 407) (.node (some 136) (.node (some 346) .nil .nil) .nil) (.node (some
  440) (.node (some 682) .nil .nil) .nil)) (.node (some 116) (.node (some 332) (.node (some 454)
  .nil .nil) .nil) (.node (some 0) (.node (some 470) .nil .nil) .nil)))) (.node (some 262)
  (.node (some 518) (.node (some 279) (.node (some 518) (.node (some 148) .nil .nil) .nil)
  (.node (some 312) (.node (some 554) .nil .nil) .nil)) (.node (some 410) (.node (some 134)
  (.node (some 326) .nil .nil) .nil) (.node (some 484) (.node (some 343) .nil .nil) .nil)))
  (.node (some 370) (.node (some 117) (.node (some 330) (.node (some 474) .nil .nil) .nil)
  (.node (some 1) (.node (some 86) .nil .nil) .nil)) (.node (some 262) (.node (some 460) (.node
  (some 44) .nil .nil) .nil) (.node (some 343) (.node (some 598) .nil .nil) .nil))))) (.node
  (some 451) (.node (some 1) (.node (some 454) (.node (some 46) (.node (some 454) (.node (some
  117) .nil .nil) .nil) (.node (some 248) (.node (some 155) .nil .nil) .nil)) (.node (some 346)
  (.node (some 521) (.node (some 262) .nil .nil) .nil) (.node (some 420) (.node (some 278) .nil
  .nil) .nil))) (.node (some 316) (.node (some 471) (.node (some 265) (.node (some 410) .nil
  .nil) .nil) (.node (some 504) (.node (some 22) .nil .nil) .nil)) (.node (some 1) (.node (some
  396) (.node (some 518) .nil .nil) .nil) (.node (some 279) (.node (some 534) .nil .nil)
  .nil)))) (.node (some 326) (.node (some 1) (.node (some 343) (.node (some 124) (.node (some
  282) .nil .nil) .nil) (.node (some 376) (.node (some 618) .nil .nil) .nil)) (.node (some 474)
  (.node (some 268) (.node (some 390) .nil .nil) .nil) (.node (some 44) (.node (some 406) .nil
  .nil) .nil))) (.node (some 434) (.node (some 148) (.node (some 393) (.node (some 116) .nil
  .nil) .nil) (.node (some 292) (.node (some 150) .nil .nil) .nil)) (.node (some 326) (.node
  (some 524) (.node (some 61) .nil .nil) .nil) (.node (some 407) (.node (some 662) .nil .nil)
  .nil))))))) (.node (some 275) (.node (some 307) (.node (some 371) (.node (some 499) (.node
  (some 374) (.node (some 482) (.node (some 374) (.node (some 455) .nil .nil) .nil) (.node (some
  163) (.node (some 42) .nil .nil) .nil)) (.node (some 266) (.node (some 441) (.node (some 34)
  .nil .nil) .nil) (.node (some 340) (.node (some 198) .nil .nil) .nil))) (.node (some 154)
  (.node (some 391) (.node (some 41) (.node (some 330) .nil .nil) .nil) (.node (some 424) (.node
  (some 666) .nil .nil) .nil)) (.node (some 522) (.node (some 316) (.node (some 438) .nil .nil)
  .nil) (.node (some 1) (.node (some 454) .nil .nil) .nil)))) (.node (some 246) (.node (some
  503) (.node (some 263) (.node (some 503) (.node (some 132) .nil .nil) .nil) (.node (some 296)
  (.node (some 0) .nil .nil) .nil)) (.node (some 394) (.node (some 165) (.node (some 310) .nil
  .nil) .nil) (.node (some 468) (.node (some 326) .nil .nil) .nil))) (.node (some 354) (.node
  (some 519) (.node (some 313) (.node (some 458) .nil .nil) .nil) (.node (some 36) (.node (some
  70) .nil .nil) .nil)) (.node (some 246) (.node (some 444) (.node (some 1) .nil .nil) .nil)
  (.node (some 327) (.node (some 582) .nil .nil) .nil))))) (.node (some 435) (.node (some 159)
  (.node (some 438) (.node (some 1) (.node (some 438) (.node (some 519) .nil .nil) .nil) (.node
  (some 1) (.node (some 139) .nil .nil) .nil)) (.node (some 330) (.node (some 505) (.node (some
  246) .nil .nil) .nil) (.node (some 404) (.node (some 262) .nil .nil) .nil))) (.node (some 290)
  (.node (some 455) (.node (some 249) (.node (some 394) .nil .nil) .nil) (.node (some 488)
  (.node (some 6) .nil .nil) .nil)) (.node (some 34) (.node (some 380) (.node (some 503) .nil
  .nil) .nil) (.node (some 263) (.node (some 518) .nil .nil) .nil)))) (.node (some 310) (.node
  (some 1) (.node (some 327) (.node (some 1) (.node (some 266) .nil .nil) .nil) (.node (some
  360) (.node (some 602) .nil .nil) .nil)) (.node (some 458) (.node (some 252) (.node (some 374)
  .nil .nil) .nil) (.node (some 1) (.node (some 390) .nil .nil) .nil))) (.node (some 418) (.node
  (some 132) (.node (some 377) (.node (some 522) .nil .nil) .nil) (.node (some 276) (.node (some
  134) .nil .nil) .nil)) (.node (some 310) (.node (some 508) (.node (some 1) .nil .nil) .nil)
  (.node (some 391) (.node (some 646) .nil .nil) .nil)))))) (.node (some 339) (.node (some 403)
  (.node (some 0) (.node (some 406) (.node (some 514) (.node (some 406) (.node (some 487) .nil
  .nil) .nil) (.node (some 1) (.node (some 141) .nil .nil) .nil)) (.node (some 298) (.node (some
  473) (.node (some 142) .nil .nil) .nil) (.node (some 372) (.node (some 230) .nil .nil) .nil)))
  (.node (some 258) (.node (some 423) (.node (some 152) (.node (some 362) .nil .nil) .nil)
  (.node (some 456) (.node (some 0) .nil .nil) .nil)) (.node (some 110) (.node (some 348) (.node
  (some 470) .nil .nil) .nil) (.node (some 1) (.node (some 486) .nil .nil) .nil)))) (.node (some
  278) (.node (some 1) (.node (some 295) (.node (some 533) (.node (some 234) .nil .nil) .nil)
  (.node (some 328) (.node (some 570) .nil .nil) .nil)) (.node (some 426) (.node (some 150)
  (.node (some 343) .nil .nil) .nil) (.node (some 500) (.node (some 359) .nil .nil) .nil)))
  (.node (some 386) (.node (some 111) (.node (some 345) (.node (some 490) .nil .nil) .nil)
  (.node (some 244) (.node (some 102) .nil .nil) .nil)) (.node (some 278) (.node (some 476)
  (.node (some 39) .nil .nil) .nil) (.node (some 359) (.node (some 615) .nil .nil) .nil)))))
  (.node (some 467) (.node (some 144) (.node (some 470) (.node (some 1) (.node (some 470) (.node
  (some 111) .nil .nil) .nil) (.node (some 264) (.node (some 1) .nil .nil) .nil)) (.node (some
  362) (.node (some 119) (.node (some 278) .nil .nil) .nil) (.node (some 436) (.node (some 294)
  .nil .nil) .nil))) (.node (some 322) (.node (some 487) (.node (some 281) (.node (some 426)
  .nil .nil) .nil) (.node (some 520) (.node (some 38) .nil .nil) .nil)) (.node (some 142) (.node
  (some 412) (.node (some 533) .nil .nil) .nil) (.node (some 295) (.node (some 550) .nil .nil)
  .nil)))) (.node (some 343) (.node (some 46) (.node (some 359) (.node (some 1) (.node (some
  298) .nil .nil) .nil) (.node (some 392) (.node (some 634) .nil .nil) .nil)) (.node (some 490)
  (.node (some 284) (.node (some 406) .nil .nil) .nil) (.node (some 1) (.node (some 422) .nil
  .nil) .nil))) (.node (some 450) (.node (some 234) (.node (some 409) (.node (some 110) .nil
  .nil) .nil) (.node (some 308) (.node (some 166) .nil .nil) .nil)) (.node (some 343) (.node
  (some 118) (.node (some 77) .nil .nil) .nil) (.node (some 423) (.node (some 678) .nil .nil)
  .nil))))))))))) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some
  246) (.node (some 278) (.node (some 343) (.node (some 470) (.node (some 345) (.node (some 453)
  (.node (some 345) (.node (some 426) .nil .nil) (.node (some 681) .nil .nil)) (.node (some 121)
  (.node (some 80) .nil .nil) .nil)) (.node (some 237) (.node (some 412) (.node (some 113) .nil
  .nil) .nil) (.node (some 311) (.node (some 169) .nil .nil) .nil))) (.node (some 1) (.node
  (some 362) (.node (some 1) (.node (some 301) .nil .nil) .nil) (.node (some 395) (.node (some
  638) .nil .nil) .nil)) (.node (some 493) (.node (some 287) (.node (some 409) .nil .nil) .nil)
  (.node (some 35) (.node (some 425) .nil .nil) .nil)))) (.node (some 147) (.node (some 473)
  (.node (some 234) (.node (some 473) (.node (some 114) .nil .nil) .nil) (.node (some 267)
  (.node (some 1) .nil .nil) .nil)) (.node (some 365) (.node (some 122) (.node (some 281) .nil
  .nil) .nil) (.node (some 439) (.node (some 297) .nil .nil) .nil))) (.node (some 325) (.node
  (some 490) (.node (some 284) (.node (some 429) .nil .nil) .nil) (.node (some 523) (.node (some
  41) .nil .nil) .nil)) (.node (some 145) (.node (some 415) (.node (some 536) .nil .nil) .nil)
  (.node (some 298) (.node (some 553) .nil .nil) .nil))))) (.node (some 406) (.node (some 116)
  (.node (some 409) (.node (some 517) (.node (some 409) (.node (some 490) .nil .nil) .nil)
  (.node (some 131) (.node (some 144) .nil .nil) .nil)) (.node (some 301) (.node (some 476)
  (.node (some 145) .nil .nil) .nil) (.node (some 375) (.node (some 233) .nil .nil) .nil)))
  (.node (some 261) (.node (some 426) (.node (some 155) (.node (some 365) .nil .nil) .nil)
  (.node (some 459) (.node (some 1) .nil .nil) .nil)) (.node (some 113) (.node (some 351) (.node
  (some 473) .nil .nil) .nil) (.node (some 234) (.node (some 489) .nil .nil) .nil)))) (.node
  (some 281) (.node (some 1) (.node (some 298) (.node (some 536) (.node (some 237) .nil .nil)
  .nil) (.node (some 331) (.node (some 573) .nil .nil) .nil)) (.node (some 429) (.node (some
  153) (.node (some 345) .nil .nil) .nil) (.node (some 503) (.node (some 361) .nil .nil) .nil)))
  (.node (some 389) (.node (some 114) (.node (some 348) (.node (some 493) .nil .nil) .nil)
  (.node (some 247) (.node (some 105) .nil .nil) .nil)) (.node (some 281) (.node (some 479)
  (.node (some 42) .nil .nil) .nil) (.node (some 362) (.node (some 617) .nil .nil) .nil))))))
  (.node (some 310) (.node (some 374) (.node (some 503) (.node (some 377) (.node (some 485)
  (.node (some 377) (.node (some 458) .nil .nil) .nil) (.node (some 166) (.node (some 45) .nil
  .nil) .nil)) (.node (some 269) (.node (some 444) (.node (some 37) .nil .nil) .nil) (.node
  (some 343) (.node (some 201) .nil .nil) .nil))) (.node (some 697) (.node (some 394) (.node
  (some 44) (.node (some 333) .nil .nil) .nil) (.node (some 427) (.node (some 669) .nil .nil)
  .nil)) (.node (some 524) (.node (some 319) (.node (some 441) .nil .nil) .nil) (.node (some 35)
  (.node (some 457) .nil .nil) .nil)))) (.node (some 249) (.node (some 505) (.node (some 266)
  (.node (some 505) (.node (some 135) .nil .nil) .nil) (.node (some 299) (.node (some 541) .nil
  .nil) .nil)) (.node (some 397) (.node (some 0) (.node (some 313) .nil .nil) .nil) (.node (some
  471) (.node (some 330) .nil .nil) .nil))) (.node (some 357) (.node (some 522) (.node (some
  316) (.node (some 461) .nil .nil) .nil) (.node (some 39) (.node (some 74) .nil .nil) .nil))
  (.node (some 249) (.node (some 447) (.node (some 1) .nil .nil) .nil) (.node (some 330) (.node
  (some 585) .nil .nil) .nil))))) (.node (some 438) (.node (some 162) (.node (some 441) (.node
  (some 33) (.node (some 441) (.node (some 522) .nil .nil) .nil) (.node (some 235) (.node (some
  142) .nil .nil) .nil)) (.node (some 333) (.node (some 508) (.node (some 249) .nil .nil) .nil)
  (.node (some 407) (.node (some 265) .nil .nil) .nil))) (.node (some 293) (.node (some 458)
  (.node (some 252) (.node (some 397) .nil .nil) .nil) (.node (some 491) (.node (some 9) .nil
  .nil) .nil)) (.node (some 37) (.node (some 383) (.node (some 505) .nil .nil) .nil) (.node
  (some 266) (.node (some 521) .nil .nil) .nil)))) (.node (some 313) (.node (some 160) (.node
  (some 330) (.node (some 1) (.node (some 269) .nil .nil) .nil) (.node (some 364) (.node (some
  605) .nil .nil) .nil)) (.node (some 461) (.node (some 255) (.node (some 377) .nil .nil) .nil)
  (.node (some 1) (.node (some 393) .nil .nil) .nil))) (.node (some 421) (.node (some 135)
  (.node (some 380) (.node (some 524) .nil .nil) .nil) (.node (some 279) (.node (some 137) .nil
  .nil) .nil)) (.node (some 313) (.node (some 511) (.node (some 48) .nil .nil) .nil) (.node
  (some 394) (.node (some 649) .nil .nil) .nil))))))) (.node (some 262) (.node (some 294) (.node
  (some 359) (.node (some 486) (.node (some 361) (.node (some 469) (.node (some 361) (.node
  (some 442) .nil .nil) (.node (some 697) .nil .nil)) (.node (some 697) (.node (some 0) .nil
  .nil) .nil)) (.node (some 253) (.node (some 428) (.node (some 164) .nil .nil) .nil) (.node
  (some 327) (.node (some 185) .nil .nil) .nil))) (.node (some 141) (.node (some 378) (.node
  (some 1) (.node (some 317) .nil .nil) .nil) (.node (some 411) (.node (some 653) .nil .nil)
  .nil)) (.node (some 509) (.node (some 303) (.node (some 425) .nil .nil) .nil) (.node (some 21)
  (.node (some 441) .nil .nil) .nil)))) (.node (some 233) (.node (some 489) (.node (some 250)
  (.node (some 489) (.node (some 166) .nil .nil) .nil) (.node (some 283) (.node (some 29) .nil
  .nil) .nil)) (.node (some 381) (.node (some 0) (.node (some 297) .nil .nil) .nil) (.node (some
  455) (.node (some 313) .nil .nil) .nil))) (.node (some 341) (.node (some 506) (.node (some
  300) (.node (some 445) .nil .nil) .nil) (.node (some 538) (.node (some 57) .nil .nil) .nil))
  (.node (some 233) (.node (some 431) (.node (some 36) .nil .nil) .nil) (.node (some 314) (.node
  (some 569) .nil .nil) .nil))))) (.node (some 422) (.node (some 110) (.node (some 425) (.node
  (some 532) (.node (some 425) (.node (some 506) .nil .nil) .nil) (.node (some 147) (.node (some
  1) .nil .nil) .nil)) (.node (some 317) (.node (some 492) (.node (some 233) .nil .nil) .nil)
  (.node (some 391) (.node (some 249) .nil .nil) .nil))) (.node (some 277) (.node (some 442)
  (.node (some 236) (.node (some 381) .nil .nil) .nil) (.node (some 475) (.node (some 0) .nil
  .nil) .nil)) (.node (some 164) (.node (some 367) (.node (some 489) .nil .nil) .nil) (.node
  (some 250) (.node (some 505) .nil .nil) .nil)))) (.node (some 297) (.node (some 109) (.node
  (some 314) (.node (some 37) (.node (some 253) .nil .nil) .nil) (.node (some 347) (.node (some
  589) .nil .nil) .nil)) (.node (some 445) (.node (some 239) (.node (some 361) .nil .nil) .nil)
  (.node (some 519) (.node (some 377) .nil .nil) .nil))) (.node (some 406) (.node (some 166)
  (.node (some 364) (.node (some 509) .nil .nil) .nil) (.node (some 263) (.node (some 121) .nil
  .nil) .nil)) (.node (some 297) (.node (some 495) (.node (some 37) .nil .nil) .nil) (.node
  (some 378) (.node (some 633) .nil .nil) .nil)))))) (.node (some 326) (.node (some 390) (.node
  (some 518) (.node (some 393) (.node (some 501) (.node (some 393) (.node (some 474) .nil .nil)
  .nil) (.node (some 39) (.node (some 1) .nil .nil) .nil)) (.node (some 285) (.node (some 460)
  (.node (some 129) .nil .nil) .nil) (.node (some 359) (.node (some 217) .nil .nil) .nil)))
  (.node (some 245) (.node (some 410) (.node (some 139) (.node (some 349) .nil .nil) .nil)
  (.node (some 443) (.node (some 685) .nil .nil) .nil)) (.node (some 119) (.node (some 335)
  (.node (some 457) .nil .nil) .nil) (.node (some 1) (.node (some 473) .nil .nil) .nil))))
  (.node (some 265) (.node (some 521) (.node (some 282) (.node (some 521) (.node (some 151) .nil
  .nil) .nil) (.node (some 315) (.node (some 557) .nil .nil) .nil)) (.node (some 413) (.node
  (some 137) (.node (some 330) .nil .nil) .nil) (.node (some 487) (.node (some 345) .nil .nil)
  .nil))) (.node (some 373) (.node (some 120) (.node (some 332) (.node (some 477) .nil .nil)
  .nil) (.node (some 1) (.node (some 90) .nil .nil) .nil)) (.node (some 265) (.node (some 463)
  (.node (some 697) .nil .nil) .nil) (.node (some 346) (.node (some 601) .nil .nil) .nil)))))
  (.node (some 454) (.node (some 131) (.node (some 457) (.node (some 1) (.node (some 457) (.node
  (some 120) .nil .nil) .nil) (.node (some 251) (.node (some 0) .nil .nil) .nil)) (.node (some
  349) (.node (some 524) (.node (some 265) .nil .nil) .nil) (.node (some 423) (.node (some 281)
  .nil .nil) .nil))) (.node (some 309) (.node (some 474) (.node (some 268) (.node (some 413)
  .nil .nil) .nil) (.node (some 507) (.node (some 25) .nil .nil) .nil)) (.node (some 129) (.node
  (some 399) (.node (some 521) .nil .nil) .nil) (.node (some 282) (.node (some 537) .nil .nil)
  .nil)))) (.node (some 330) (.node (some 33) (.node (some 346) (.node (some 127) (.node (some
  285) .nil .nil) .nil) (.node (some 379) (.node (some 621) .nil .nil) .nil)) (.node (some 477)
  (.node (some 271) (.node (some 393) .nil .nil) .nil) (.node (some 697) (.node (some 409) .nil
  .nil) .nil))) (.node (some 438) (.node (some 151) (.node (some 396) (.node (some 119) .nil
  .nil) .nil) (.node (some 295) (.node (some 153) .nil .nil) .nil)) (.node (some 330) (.node
  (some 538) (.node (some 64) .nil .nil) .nil) (.node (some 410) (.node (some 665) .nil .nil)
  .nil)))))))) (.node (some 238) (.node (some 254) (.node (some 286) (.node (some 350) (.node
  (some 478) (.node (some 353) (.node (some 461) (.node (some 353) (.node (some 434) .nil .nil)
  (.node (some 689) .nil .nil)) (.node (some 0) (.node (some 88) .nil .nil) .nil)) (.node (some
  245) (.node (some 420) (.node (some 1) .nil .nil) .nil) (.node (some 319) (.node (some 177)
  .nil .nil) .nil))) (.node (some 133) (.node (some 370) (.node (some 165) (.node (some 309)
  .nil .nil) .nil) (.node (some 403) (.node (some 645) .nil .nil) .nil)) (.node (some 501)
  (.node (some 295) (.node (some 417) .nil .nil) .nil) (.node (some 43) (.node (some 433) .nil
  .nil) .nil)))) (.node (some 155) (.node (some 481) (.node (some 242) (.node (some 481) (.node
  (some 158) .nil .nil) .nil) (.node (some 275) (.node (some 21) .nil .nil) .nil)) (.node (some
  373) (.node (some 1) (.node (some 289) .nil .nil) .nil) (.node (some 447) (.node (some 305)
  .nil .nil) .nil))) (.node (some 333) (.node (some 498) (.node (some 292) (.node (some 438)
  .nil .nil) .nil) (.node (some 530) (.node (some 49) .nil .nil) .nil)) (.node (some 153) (.node
  (some 423) (.node (some 1) .nil .nil) .nil) (.node (some 316) (.node (some 561) .nil .nil)
  .nil))))) (.node (some 414) (.node (some 124) (.node (some 417) (.node (some 524) (.node (some
  417) (.node (some 498) .nil .nil) .nil) (.node (some 139) (.node (some 152) .nil .nil) .nil))
  (.node (some 309) (.node (some 484) (.node (some 153) .nil .nil) .nil) (.node (some 383)
  (.node (some 241) .nil .nil) .nil))) (.node (some 269) (.node (some 434) (.node (some 1)
  (.node (some 373) .nil .nil) .nil) (.node (some 467) (.node (some 40) .nil .nil) .nil)) (.node
  (some 1) (.node (some 359) (.node (some 481) .nil .nil) .nil) (.node (some 242) (.node (some
  497) .nil .nil) .nil)))) (.node (some 289) (.node (some 123) (.node (some 316) (.node (some 1)
  (.node (some 245) .nil .nil) .nil) (.node (some 339) (.node (some 581) .nil .nil) .nil))
  (.node (some 438) (.node (some 1) (.node (some 353) .nil .nil) .nil) (.node (some 511) (.node
  (some 369) .nil .nil) .nil))) (.node (some 397) (.node (some 158) (.node (some 356) (.node
  (some 501) .nil .nil) .nil) (.node (some 255) (.node (some 113) .nil .nil) .nil)) (.node (some
  289) (.node (some 487) (.node (some 1) .nil .nil) .nil) (.node (some 370) (.node (some 625)
  .nil .nil) .nil)))))) (.node (some 318) (.node (some 382) (.node (some 510) (.node (some 385)
  (.node (some 493) (.node (some 385) (.node (some 466) .nil .nil) .nil) (.node (some 1) (.node
  (some 109) .nil .nil) .nil)) (.node (some 277) (.node (some 452) (.node (some 45) .nil .nil)
  .nil) (.node (some 351) (.node (some 209) .nil .nil) .nil))) (.node (some 237) (.node (some
  402) (.node (some 131) (.node (some 341) .nil .nil) .nil) (.node (some 435) (.node (some 677)
  .nil .nil) .nil)) (.node (some 1) (.node (some 327) (.node (some 449) .nil .nil) .nil) (.node
  (some 43) (.node (some 465) .nil .nil) .nil)))) (.node (some 257) (.node (some 513) (.node
  (some 274) (.node (some 513) (.node (some 143) .nil .nil) .nil) (.node (some 307) (.node (some
  549) .nil .nil) .nil)) (.node (some 406) (.node (some 129) (.node (some 321) .nil .nil) .nil)
  (.node (some 479) (.node (some 337) .nil .nil) .nil))) (.node (some 365) (.node (some 697)
  (.node (some 324) (.node (some 469) .nil .nil) .nil) (.node (some 697) (.node (some 81) .nil
  .nil) .nil)) (.node (some 257) (.node (some 455) (.node (some 39) .nil .nil) .nil) (.node
  (some 338) (.node (some 593) .nil .nil) .nil))))) (.node (some 446) (.node (some 1) (.node
  (some 449) (.node (some 41) (.node (some 449) (.node (some 697) .nil .nil) .nil) (.node (some
  243) (.node (some 150) .nil .nil) .nil)) (.node (some 341) (.node (some 516) (.node (some 257)
  .nil .nil) .nil) (.node (some 415) (.node (some 273) .nil .nil) .nil))) (.node (some 301)
  (.node (some 466) (.node (some 260) (.node (some 406) .nil .nil) .nil) (.node (some 499)
  (.node (some 17) .nil .nil) .nil)) (.node (some 45) (.node (some 391) (.node (some 513) .nil
  .nil) .nil) (.node (some 274) (.node (some 529) .nil .nil) .nil)))) (.node (some 321) (.node
  (some 0) (.node (some 338) (.node (some 119) (.node (some 277) .nil .nil) .nil) (.node (some
  371) (.node (some 613) .nil .nil) .nil)) (.node (some 469) (.node (some 263) (.node (some 385)
  .nil .nil) .nil) (.node (some 39) (.node (some 401) .nil .nil) .nil))) (.node (some 429)
  (.node (some 143) (.node (some 388) (.node (some 1) .nil .nil) .nil) (.node (some 287) (.node
  (some 145) .nil .nil) .nil)) (.node (some 321) (.node (some 519) (.node (some 56) .nil .nil)
  .nil) (.node (some 402) (.node (some 657) .nil .nil) .nil))))))) (.node (some 270) (.node
  (some 316) (.node (some 366) (.node (some 494) (.node (some 369) (.node (some 477) (.node
  (some 369) (.node (some 450) .nil .nil) .nil) (.node (some 158) (.node (some 37) .nil .nil)
  .nil)) (.node (some 261) (.node (some 436) (.node (some 1) .nil .nil) .nil) (.node (some 335)
  (.node (some 193) .nil .nil) .nil))) (.node (some 149) (.node (some 386) (.node (some 36)
  (.node (some 325) .nil .nil) .nil) (.node (some 419) (.node (some 661) .nil .nil) .nil))
  (.node (some 517) (.node (some 311) (.node (some 433) .nil .nil) .nil) (.node (some 29) (.node
  (some 449) .nil .nil) .nil)))) (.node (some 241) (.node (some 497) (.node (some 258) (.node
  (some 497) (.node (some 1) .nil .nil) .nil) (.node (some 291) (.node (some 15) .nil .nil)
  .nil)) (.node (some 389) (.node (some 160) (.node (some 305) .nil .nil) .nil) (.node (some
  463) (.node (some 321) .nil .nil) .nil))) (.node (some 349) (.node (some 514) (.node (some
  308) (.node (some 453) .nil .nil) .nil) (.node (some 1) (.node (some 65) .nil .nil) .nil))
  (.node (some 241) (.node (some 439) (.node (some 44) .nil .nil) .nil) (.node (some 322) (.node
  (some 577) .nil .nil) .nil))))) (.node (some 430) (.node (some 1) (.node (some 433) (.node
  (some 540) (.node (some 433) (.node (some 514) .nil .nil) .nil) (.node (some 155) (.node (some
  134) .nil .nil) .nil)) (.node (some 325) (.node (some 500) (.node (some 241) .nil .nil) .nil)
  (.node (some 399) (.node (some 257) .nil .nil) .nil))) (.node (some 285) (.node (some 450)
  (.node (some 244) (.node (some 389) .nil .nil) .nil) (.node (some 483) (.node (some 1) .nil
  .nil) .nil)) (.node (some 1) (.node (some 375) (.node (some 497) .nil .nil) .nil) (.node (some
  258) (.node (some 513) .nil .nil) .nil)))) (.node (some 305) (.node (some 1) (.node (some 322)
  (.node (some 45) (.node (some 261) .nil .nil) .nil) (.node (some 355) (.node (some 597) .nil
  .nil) .nil)) (.node (some 453) (.node (some 247) (.node (some 369) .nil .nil) .nil) (.node
  (some 538) (.node (some 385) .nil .nil) .nil))) (.node (some 413) (.node (some 1) (.node (some
  372) (.node (some 517) .nil .nil) .nil) (.node (some 271) (.node (some 129) .nil .nil) .nil))
  (.node (some 305) (.node (some 503) (.node (some 45) .nil .nil) .nil) (.node (some 386) (.node
  (some 641) .nil .nil) .nil)))))) (.node (some 334) (.node (some 398) (.node (some 537) (.node
  (some 401) (.node (some 509) (.node (some 401) (.node (some 482) .nil .nil) .nil) (.node (some
  697) (.node (some 136) .nil .nil) .nil)) (.node (some 293) (.node (some 468) (.node (some 137)
  .nil .nil) .nil) (.node (some 367) (.node (some 225) .nil .nil) .nil))) (.node (some 253)
  (.node (some 418) (.node (some 147) (.node (some 357) .nil .nil) .nil) (.node (some 451)
  (.node (some 693) .nil .nil) .nil)) (.node (some 127) (.node (some 343) (.node (some 465) .nil
  .nil) .nil) (.node (some 1) (.node (some 481) .nil .nil) .nil)))) (.node (some 273) (.node
  (some 540) (.node (some 290) (.node (some 528) (.node (some 1) .nil .nil) .nil) (.node (some
  323) (.node (some 565) .nil .nil) .nil)) (.node (some 421) (.node (some 145) (.node (some 337)
  .nil .nil) .nil) (.node (some 495) (.node (some 353) .nil .nil) .nil))) (.node (some 381)
  (.node (some 697) (.node (some 340) (.node (some 485) .nil .nil) .nil) (.node (some 239)
  (.node (some 97) .nil .nil) .nil)) (.node (some 273) (.node (some 471) (.node (some 34) .nil
  .nil) .nil) (.node (some 354) (.node (some 609) .nil .nil) .nil))))) (.node (some 463) (.node
  (some 139) (.node (some 465) (.node (some 1) (.node (some 465) (.node (some 697) .nil .nil)
  .nil) (.node (some 259) (.node (some 1) .nil .nil) .nil)) (.node (some 357) (.node (some 1)
  (.node (some 273) .nil .nil) .nil) (.node (some 431) (.node (some 289) .nil .nil) .nil)))
  (.node (some 317) (.node (some 482) (.node (some 276) (.node (some 421) .nil .nil) .nil)
  (.node (some 515) (.node (some 33) .nil .nil) .nil)) (.node (some 137) (.node (some 407)
  (.node (some 528) .nil .nil) .nil) (.node (some 290) (.node (some 545) .nil .nil) .nil))))
  (.node (some 337) (.node (some 41) (.node (some 354) (.node (some 113) (.node (some 293) .nil
  .nil) .nil) (.node (some 387) (.node (some 629) .nil .nil) .nil)) (.node (some 485) (.node
  (some 279) (.node (some 401) .nil .nil) .nil) (.node (some 16) (.node (some 417) .nil .nil)
  .nil))) (.node (some 445) (.node (some 1) (.node (some 404) (.node (some 127) .nil .nil) .nil)
  (.node (some 303) (.node (some 161) .nil .nil) .nil)) (.node (some 337) (.node (some 1) (.node
  (some 72) .nil .nil) .nil) (.node (some 418) (.node (some 673) .nil .nil) .nil))))))))) (.node
  (some 1) (.node (some 234) (.node (some 250) (.node (some 282) (.node (some 346) (.node (some
  474) (.node (some 349) (.node (some 457) (.node (some 349) (.node (some 430) .nil .nil) (.node
  (some 685) .nil .nil)) (.node (some 125) (.node (some 84) .nil .nil) .nil)) (.node (some 241)
  (.node (some 416) (.node (some 1) .nil .nil) .nil) (.node (some 315) (.node (some 173) .nil
  .nil) .nil))) (.node (some 129) (.node (some 366) (.node (some 161) (.node (some 305) .nil
  .nil) .nil) (.node (some 399) (.node (some 641) .nil .nil) .nil)) (.node (some 497) (.node
  (some 291) (.node (some 413) .nil .nil) .nil) (.node (some 39) (.node (some 429) .nil .nil)
  .nil)))) (.node (some 151) (.node (some 477) (.node (some 238) (.node (some 477) (.node (some
  1) .nil .nil) .nil) (.node (some 271) (.node (some 1) .nil .nil) .nil)) (.node (some 369)
  (.node (some 126) (.node (some 285) .nil .nil) .nil) (.node (some 443) (.node (some 301) .nil
  .nil) .nil))) (.node (some 330) (.node (some 494) (.node (some 288) (.node (some 433) .nil
  .nil) .nil) (.node (some 526) (.node (some 45) .nil .nil) .nil)) (.node (some 149) (.node
  (some 419) (.node (some 540) .nil .nil) .nil) (.node (some 316) (.node (some 557) .nil .nil)
  .nil))))) (.node (some 410) (.node (some 120) (.node (some 413) (.node (some 521) (.node (some
  413) (.node (some 494) .nil .nil) .nil) (.node (some 135) (.node (some 148) .nil .nil) .nil))
  (.node (some 305) (.node (some 480) (.node (some 149) .nil .nil) .nil) (.node (some 379)
  (.node (some 237) .nil .nil) .nil))) (.node (some 265) (.node (some 430) (.node (some 1)
  (.node (some 369) .nil .nil) .nil) (.node (some 463) (.node (some 36) .nil .nil) .nil)) (.node
  (some 1) (.node (some 355) (.node (some 477) .nil .nil) .nil) (.node (some 238) (.node (some
  493) .nil .nil) .nil)))) (.node (some 285) (.node (some 119) (.node (some 316) (.node (some
  540) (.node (some 241) .nil .nil) .nil) (.node (some 335) (.node (some 577) .nil .nil) .nil))
  (.node (some 433) (.node (some 697) (.node (some 349) .nil .nil) .nil) (.node (some 507)
  (.node (some 365) .nil .nil) .nil))) (.node (some 393) (.node (some 1) (.node (some 352)
  (.node (some 497) .nil .nil) .nil) (.node (some 251) (.node (some 109) .nil .nil) .nil))
  (.node (some 285) (.node (some 483) (.node (some 46) .nil .nil) .nil) (.node (some 366) (.node
  (some 621) .nil .nil) .nil)))))) (.node (some 314) (.node (some 378) (.node (some 506) (.node
  (some 381) (.node (some 489) (.node (some 381) (.node (some 463) .nil .nil) .nil) (.node (some
  1) (.node (some 1) .nil .nil) .nil)) (.node (some 273) (.node (some 448) (.node (some 41) .nil
  .nil) .nil) (.node (some 347) (.node (some 205) .nil .nil) .nil))) (.node (some 233) (.node
  (some 398) (.node (some 0) (.node (some 337) .nil .nil) .nil) (.node (some 431) (.node (some
  673) .nil .nil) .nil)) (.node (some 540) (.node (some 323) (.node (some 445) .nil .nil) .nil)
  (.node (some 39) (.node (some 461) .nil .nil) .nil)))) (.node (some 253) (.node (some 509)
  (.node (some 270) (.node (some 509) (.node (some 139) .nil .nil) .nil) (.node (some 303)
  (.node (some 545) .nil .nil) .nil)) (.node (some 401) (.node (some 1) (.node (some 317) .nil
  .nil) .nil) (.node (some 475) (.node (some 333) .nil .nil) .nil))) (.node (some 361) (.node
  (some 537) (.node (some 320) (.node (some 465) .nil .nil) .nil) (.node (some 43) (.node (some
  77) .nil .nil) .nil)) (.node (some 253) (.node (some 451) (.node (some 35) .nil .nil) .nil)
  (.node (some 334) (.node (some 589) .nil .nil) .nil))))) (.node (some 442) (.node (some 166)
  (.node (some 445) (.node (some 37) (.node (some 445) (.node (some 537) .nil .nil) .nil) (.node
  (some 239) (.node (some 146) .nil .nil) .nil)) (.node (some 337) (.node (some 512) (.node
  (some 253) .nil .nil) .nil) (.node (some 411) (.node (some 269) .nil .nil) .nil))) (.node
  (some 297) (.node (some 463) (.node (some 256) (.node (some 401) .nil .nil) .nil) (.node (some
  495) (.node (some 13) .nil .nil) .nil)) (.node (some 41) (.node (some 387) (.node (some 509)
  .nil .nil) .nil) (.node (some 270) (.node (some 525) .nil .nil) .nil)))) (.node (some 317)
  (.node (some 164) (.node (some 334) (.node (some 1) (.node (some 273) .nil .nil) .nil) (.node
  (some 367) (.node (some 609) .nil .nil) .nil)) (.node (some 465) (.node (some 259) (.node
  (some 381) .nil .nil) .nil) (.node (some 35) (.node (some 397) .nil .nil) .nil))) (.node (some
  425) (.node (some 139) (.node (some 384) (.node (some 540) .nil .nil) .nil) (.node (some 283)
  (.node (some 141) .nil .nil) .nil)) (.node (some 317) (.node (some 515) (.node (some 52) .nil
  .nil) .nil) (.node (some 398) (.node (some 653) .nil .nil) .nil))))))) (.node (some 266)
  (.node (some 298) (.node (some 362) (.node (some 490) (.node (some 365) (.node (some 473)
  (.node (some 365) (.node (some 446) .nil .nil) .nil) (.node (some 1) (.node (some 33) .nil
  .nil) .nil)) (.node (some 257) (.node (some 432) (.node (some 0) .nil .nil) .nil) (.node (some
  331) (.node (some 189) .nil .nil) .nil))) (.node (some 145) (.node (some 382) (.node (some 1)
  (.node (some 321) .nil .nil) .nil) (.node (some 415) (.node (some 657) .nil .nil) .nil))
  (.node (some 513) (.node (some 307) (.node (some 429) .nil .nil) .nil) (.node (some 25) (.node
  (some 445) .nil .nil) .nil)))) (.node (some 237) (.node (some 493) (.node (some 254) (.node
  (some 493) (.node (some 1) .nil .nil) .nil) (.node (some 287) (.node (some 0) .nil .nil)
  .nil)) (.node (some 385) (.node (some 1) (.node (some 301) .nil .nil) .nil) (.node (some 459)
  (.node (some 317) .nil .nil) .nil))) (.node (some 345) (.node (some 510) (.node (some 304)
  (.node (some 449) .nil .nil) .nil) (.node (some 0) (.node (some 61) .nil .nil) .nil)) (.node
  (some 237) (.node (some 435) (.node (some 40) .nil .nil) .nil) (.node (some 318) (.node (some
  573) .nil .nil) .nil))))) (.node (some 426) (.node (some 114) (.node (some 429) (.node (some
  536) (.node (some 429) (.node (some 510) .nil .nil) .nil) (.node (some 151) (.node (some 130)
  .nil .nil) .nil)) (.node (some 321) (.node (some 496) (.node (some 237) .nil .nil) .nil)
  (.node (some 395) (.node (some 253) .nil .nil) .nil))) (.node (some 281) (.node (some 446)
  (.node (some 240) (.node (some 385) .nil .nil) .nil) (.node (some 479) (.node (some 1) .nil
  .nil) .nil)) (.node (some 0) (.node (some 371) (.node (some 493) .nil .nil) .nil) (.node (some
  254) (.node (some 509) .nil .nil) .nil)))) (.node (some 301) (.node (some 113) (.node (some
  318) (.node (some 41) (.node (some 257) .nil .nil) .nil) (.node (some 351) (.node (some 593)
  .nil .nil) .nil)) (.node (some 449) (.node (some 243) (.node (some 365) .nil .nil) .nil)
  (.node (some 523) (.node (some 381) .nil .nil) .nil))) (.node (some 409) (.node (some 1)
  (.node (some 368) (.node (some 513) .nil .nil) .nil) (.node (some 267) (.node (some 125) .nil
  .nil) .nil)) (.node (some 301) (.node (some 499) (.node (some 41) .nil .nil) .nil) (.node
  (some 382) (.node (some 638) .nil .nil) .nil)))))) (.node (some 330) (.node (some 394) (.node
  (some 522) (.node (some 397) (.node (some 505) (.node (some 397) (.node (some 478) .nil .nil)
  .nil) (.node (some 43) (.node (some 132) .nil .nil) .nil)) (.node (some 289) (.node (some 464)
  (.node (some 133) .nil .nil) .nil) (.node (some 364) (.node (some 221) .nil .nil) .nil)))
  (.node (some 249) (.node (some 414) (.node (some 143) (.node (some 353) .nil .nil) .nil)
  (.node (some 447) (.node (some 689) .nil .nil) .nil)) (.node (some 123) (.node (some 339)
  (.node (some 461) .nil .nil) .nil) (.node (some 1) (.node (some 477) .nil .nil) .nil))))
  (.node (some 269) (.node (some 524) (.node (some 286) (.node (some 524) (.node (some 155) .nil
  .nil) .nil) (.node (some 319) (.node (some 561) .nil .nil) .nil)) (.node (some 417) (.node
  (some 141) (.node (some 333) .nil .nil) .nil) (.node (some 491) (.node (some 349) .nil .nil)
  .nil))) (.node (some 377) (.node (some 124) (.node (some 336) (.node (some 481) .nil .nil)
  .nil) (.node (some 235) (.node (some 93) .nil .nil) .nil)) (.node (some 269) (.node (some 467)
  (.node (some 1) .nil .nil) .nil) (.node (some 350) (.node (some 605) .nil .nil) .nil)))))
  (.node (some 458) (.node (some 135) (.node (some 461) (.node (some 1) (.node (some 461) (.node
  (some 124) .nil .nil) .nil) (.node (some 255) (.node (some 1) .nil .nil) .nil)) (.node (some
  353) (.node (some 539) (.node (some 269) .nil .nil) .nil) (.node (some 427) (.node (some 285)
  .nil .nil) .nil))) (.node (some 313) (.node (some 478) (.node (some 272) (.node (some 417)
  .nil .nil) .nil) (.node (some 511) (.node (some 29) .nil .nil) .nil)) (.node (some 133) (.node
  (some 403) (.node (some 524) .nil .nil) .nil) (.node (some 286) (.node (some 541) .nil .nil)
  .nil)))) (.node (some 333) (.node (some 37) (.node (some 350) (.node (some 109) (.node (some
  289) .nil .nil) .nil) (.node (some 383) (.node (some 625) .nil .nil) .nil)) (.node (some 481)
  (.node (some 275) (.node (some 397) .nil .nil) .nil) (.node (some 1) (.node (some 413) .nil
  .nil) .nil))) (.node (some 441) (.node (some 155) (.node (some 400) (.node (some 123) .nil
  .nil) .nil) (.node (some 299) (.node (some 157) .nil .nil) .nil)) (.node (some 333) (.node
  (some 0) (.node (some 68) .nil .nil) .nil) (.node (some 414) (.node (some 669) .nil .nil)
  .nil)))))))) (.node (some 242) (.node (some 258) (.node (some 290) (.node (some 354) (.node
  (some 482) (.node (some 357) (.node (some 465) (.node (some 357) (.node (some 438) .nil .nil)
  (.node (some 693) .nil .nil)) (.node (some 111) (.node (some 92) .nil .nil) .nil)) (.node
  (some 249) (.node (some 424) (.node (some 160) .nil .nil) .nil) (.node (some 323) (.node (some
  181) .nil .nil) .nil))) (.node (some 137) (.node (some 374) (.node (some 1) (.node (some 313)
  .nil .nil) .nil) (.node (some 407) (.node (some 649) .nil .nil) .nil)) (.node (some 505)
  (.node (some 299) (.node (some 421) .nil .nil) .nil) (.node (some 697) (.node (some 438) .nil
  .nil) .nil)))) (.node (some 1) (.node (some 485) (.node (some 246) (.node (some 485) (.node
  (some 162) .nil .nil) .nil) (.node (some 279) (.node (some 25) .nil .nil) .nil)) (.node (some
  377) (.node (some 112) (.node (some 293) .nil .nil) .nil) (.node (some 451) (.node (some 309)
  .nil .nil) .nil))) (.node (some 337) (.node (some 503) (.node (some 296) (.node (some 441)
  .nil .nil) .nil) (.node (some 534) (.node (some 53) .nil .nil) .nil)) (.node (some 697) (.node
  (some 427) (.node (some 1) .nil .nil) .nil) (.node (some 310) (.node (some 565) .nil .nil)
  .nil))))) (.node (some 418) (.node (some 697) (.node (some 421) (.node (some 528) (.node (some
  421) (.node (some 503) .nil .nil) .nil) (.node (some 143) (.node (some 156) .nil .nil) .nil))
  (.node (some 313) (.node (some 488) (.node (some 697) .nil .nil) .nil) (.node (some 387)
  (.node (some 245) .nil .nil) .nil))) (.node (some 273) (.node (some 438) (.node (some 1)
  (.node (some 377) .nil .nil) .nil) (.node (some 471) (.node (some 44) .nil .nil) .nil)) (.node
  (some 160) (.node (some 364) (.node (some 485) .nil .nil) .nil) (.node (some 246) (.node (some
  501) .nil .nil) .nil)))) (.node (some 293) (.node (some 127) (.node (some 310) (.node (some
  33) (.node (some 249) .nil .nil) .nil) (.node (some 343) (.node (some 585) .nil .nil) .nil))
  (.node (some 441) (.node (some 235) (.node (some 357) .nil .nil) .nil) (.node (some 515)
  (.node (some 373) .nil .nil) .nil))) (.node (some 401) (.node (some 162) (.node (some 360)
  (.node (some 505) .nil .nil) .nil) (.node (some 259) (.node (some 117) .nil .nil) .nil))
  (.node (some 293) (.node (some 491) (.node (some 33) .nil .nil) .nil) (.node (some 374) (.node
  (some 629) .nil .nil) .nil)))))) (.node (some 322) (.node (some 386) (.node (some 514) (.node
  (some 389) (.node (some 497) (.node (some 389) (.node (some 470) .nil .nil) .nil) (.node (some
  35) (.node (some 113) .nil .nil) .nil)) (.node (some 281) (.node (some 456) (.node (some 1)
  .nil .nil) .nil) (.node (some 355) (.node (some 213) .nil .nil) .nil))) (.node (some 241)
  (.node (some 406) (.node (some 135) (.node (some 345) .nil .nil) .nil) (.node (some 439)
  (.node (some 681) .nil .nil) .nil)) (.node (some 1) (.node (some 331) (.node (some 453) .nil
  .nil) .nil) (.node (some 697) (.node (some 469) .nil .nil) .nil)))) (.node (some 261) (.node
  (some 517) (.node (some 278) (.node (some 517) (.node (some 147) .nil .nil) .nil) (.node (some
  311) (.node (some 553) .nil .nil) .nil)) (.node (some 409) (.node (some 133) (.node (some 325)
  .nil .nil) .nil) (.node (some 483) (.node (some 341) .nil .nil) .nil))) (.node (some 369)
  (.node (some 116) (.node (some 328) (.node (some 473) .nil .nil) .nil) (.node (some 1) (.node
  (some 85) .nil .nil) .nil)) (.node (some 261) (.node (some 459) (.node (some 43) .nil .nil)
  .nil) (.node (some 343) (.node (some 597) .nil .nil) .nil))))) (.node (some 450) (.node (some
  1) (.node (some 453) (.node (some 45) (.node (some 453) (.node (some 116) .nil .nil) .nil)
  (.node (some 247) (.node (some 154) .nil .nil) .nil)) (.node (some 345) (.node (some 520)
  (.node (some 261) .nil .nil) .nil) (.node (some 419) (.node (some 277) .nil .nil) .nil)))
  (.node (some 305) (.node (some 470) (.node (some 264) (.node (some 409) .nil .nil) .nil)
  (.node (some 503) (.node (some 21) .nil .nil) .nil)) (.node (some 1) (.node (some 395) (.node
  (some 517) .nil .nil) .nil) (.node (some 278) (.node (some 533) .nil .nil) .nil)))) (.node
  (some 325) (.node (some 1) (.node (some 343) (.node (some 123) (.node (some 281) .nil .nil)
  .nil) (.node (some 375) (.node (some 617) .nil .nil) .nil)) (.node (some 473) (.node (some
  267) (.node (some 389) .nil .nil) .nil) (.node (some 43) (.node (some 406) .nil .nil) .nil)))
  (.node (some 433) (.node (some 147) (.node (some 392) (.node (some 1) .nil .nil) .nil) (.node
  (some 291) (.node (some 149) .nil .nil) .nil)) (.node (some 325) (.node (some 523) (.node
  (some 61) .nil .nil) .nil) (.node (some 406) (.node (some 661) .nil .nil) .nil))))))) (.node
  (some 274) (.node (some 316) (.node (some 370) (.node (some 498) (.node (some 373) (.node
  (some 481) (.node (some 373) (.node (some 454) .nil .nil) .nil) (.node (some 162) (.node (some
  41) .nil .nil) .nil)) (.node (some 265) (.node (some 440) (.node (some 33) .nil .nil) .nil)
  (.node (some 339) (.node (some 197) .nil .nil) .nil))) (.node (some 153) (.node (some 390)
  (.node (some 40) (.node (some 330) .nil .nil) .nil) (.node (some 423) (.node (some 665) .nil
  .nil) .nil)) (.node (some 521) (.node (some 315) (.node (some 438) .nil .nil) .nil) (.node
  (some 0) (.node (some 453) .nil .nil) .nil)))) (.node (some 245) (.node (some 501) (.node
  (some 262) (.node (some 501) (.node (some 131) .nil .nil) .nil) (.node (some 295) (.node (some
  697) .nil .nil) .nil)) (.node (some 393) (.node (some 164) (.node (some 309) .nil .nil) .nil)
  (.node (some 467) (.node (some 325) .nil .nil) .nil))) (.node (some 353) (.node (some 518)
  (.node (some 312) (.node (some 457) .nil .nil) .nil) (.node (some 35) (.node (some 69) .nil
  .nil) .nil)) (.node (some 245) (.node (some 443) (.node (some 0) .nil .nil) .nil) (.node (some
  326) (.node (some 581) .nil .nil) .nil))))) (.node (some 434) (.node (some 158) (.node (some
  438) (.node (some 1) (.node (some 438) (.node (some 518) .nil .nil) .nil) (.node (some 1)
  (.node (some 138) .nil .nil) .nil)) (.node (some 330) (.node (some 504) (.node (some 245) .nil
  .nil) .nil) (.node (some 403) (.node (some 261) .nil .nil) .nil))) (.node (some 289) (.node
  (some 454) (.node (some 248) (.node (some 393) .nil .nil) .nil) (.node (some 487) (.node (some
  5) .nil .nil) .nil)) (.node (some 33) (.node (some 379) (.node (some 501) .nil .nil) .nil)
  (.node (some 262) (.node (some 517) .nil .nil) .nil)))) (.node (some 309) (.node (some 1)
  (.node (some 326) (.node (some 1) (.node (some 265) .nil .nil) .nil) (.node (some 359) (.node
  (some 601) .nil .nil) .nil)) (.node (some 457) (.node (some 251) (.node (some 373) .nil .nil)
  .nil) (.node (some 0) (.node (some 389) .nil .nil) .nil))) (.node (some 417) (.node (some 131)
  (.node (some 376) (.node (some 521) .nil .nil) .nil) (.node (some 275) (.node (some 133) .nil
  .nil) .nil)) (.node (some 309) (.node (some 507) (.node (some 1) .nil .nil) .nil) (.node (some
  390) (.node (some 645) .nil .nil) .nil)))))) (.node (some 338) (.node (some 402) (.node (some
  697) (.node (some 406) (.node (some 513) (.node (some 406) (.node (some 486) .nil .nil) .nil)
  (.node (some 1) (.node (some 141) .nil .nil) .nil)) (.node (some 297) (.node (some 472) (.node
  (some 141) .nil .nil) .nil) (.node (some 371) (.node (some 229) .nil .nil) .nil))) (.node
  (some 257) (.node (some 422) (.node (some 151) (.node (some 361) .nil .nil) .nil) (.node (some
  455) (.node (some 697) .nil .nil) .nil)) (.node (some 109) (.node (some 347) (.node (some 469)
  .nil .nil) .nil) (.node (some 1) (.node (some 485) .nil .nil) .nil)))) (.node (some 277)
  (.node (some 1) (.node (some 294) (.node (some 532) (.node (some 233) .nil .nil) .nil) (.node
  (some 327) (.node (some 569) .nil .nil) .nil)) (.node (some 425) (.node (some 149) (.node
  (some 341) .nil .nil) .nil) (.node (some 499) (.node (some 357) .nil .nil) .nil))) (.node
  (some 385) (.node (some 110) (.node (some 344) (.node (some 489) .nil .nil) .nil) (.node (some
  243) (.node (some 101) .nil .nil) .nil)) (.node (some 277) (.node (some 475) (.node (some 38)
  .nil .nil) .nil) (.node (some 359) (.node (some 613) .nil .nil) .nil))))) (.node (some 466)
  (.node (some 143) (.node (some 469) (.node (some 1) (.node (some 469) (.node (some 110) .nil
  .nil) .nil) (.node (some 263) (.node (some 1) .nil .nil) .nil)) (.node (some 361) (.node (some
  118) (.node (some 277) .nil .nil) .nil) (.node (some 435) (.node (some 293) .nil .nil) .nil)))
  (.node (some 321) (.node (some 486) (.node (some 280) (.node (some 425) .nil .nil) .nil)
  (.node (some 519) (.node (some 37) .nil .nil) .nil)) (.node (some 141) (.node (some 411)
  (.node (some 532) .nil .nil) .nil) (.node (some 294) (.node (some 549) .nil .nil) .nil))))
  (.node (some 341) (.node (some 45) (.node (some 359) (.node (some 1) (.node (some 297) .nil
  .nil) .nil) (.node (some 391) (.node (some 633) .nil .nil) .nil)) (.node (some 489) (.node
  (some 283) (.node (some 406) .nil .nil) .nil) (.node (some 0) (.node (some 421) .nil .nil)
  .nil))) (.node (some 449) (.node (some 233) (.node (some 408) (.node (some 109) .nil .nil)
  .nil) (.node (some 307) (.node (some 165) .nil .nil) .nil)) (.node (some 341) (.node (some
  117) (.node (some 76) .nil .nil) .nil) (.node (some 422) (.node (some 677) .nil .nil)
  .nil)))))))))) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some 248) (.node (some
  280) (.node (some 344) (.node (some 472) (.node (some 347) (.node (some 455) (.node (some 347)
  (.node (some 428) .nil .nil) (.node (some 683) .nil .nil)) (.node (some 123) (.node (some 82)
  .nil .nil) .nil)) (.node (some 239) (.node (some 414) (.node (some 697) .nil .nil) .nil)
  (.node (some 313) (.node (some 171) .nil .nil) .nil))) (.node (some 1) (.node (some 364)
  (.node (some 159) (.node (some 303) .nil .nil) .nil) (.node (some 397) (.node (some 639) .nil
  .nil) .nil)) (.node (some 495) (.node (some 289) (.node (some 411) .nil .nil) .nil) (.node
  (some 37) (.node (some 427) .nil .nil) .nil)))) (.node (some 149) (.node (some 475) (.node
  (some 236) (.node (some 475) (.node (some 0) .nil .nil) .nil) (.node (some 269) (.node (some
  1) .nil .nil) .nil)) (.node (some 367) (.node (some 124) (.node (some 283) .nil .nil) .nil)
  (.node (some 441) (.node (some 299) .nil .nil) .nil))) (.node (some 327) (.node (some 492)
  (.node (some 286) (.node (some 431) .nil .nil) .nil) (.node (some 524) (.node (some 43) .nil
  .nil) .nil)) (.node (some 147) (.node (some 417) (.node (some 538) .nil .nil) .nil) (.node
  (some 300) (.node (some 555) .nil .nil) .nil))))) (.node (some 408) (.node (some 118) (.node
  (some 411) (.node (some 519) (.node (some 411) (.node (some 492) .nil .nil) .nil) (.node (some
  133) (.node (some 146) .nil .nil) .nil)) (.node (some 303) (.node (some 478) (.node (some 147)
  .nil .nil) .nil) (.node (some 377) (.node (some 235) .nil .nil) .nil))) (.node (some 263)
  (.node (some 428) (.node (some 697) (.node (some 367) .nil .nil) .nil) (.node (some 461)
  (.node (some 34) .nil .nil) .nil)) (.node (some 697) (.node (some 353) (.node (some 475) .nil
  .nil) .nil) (.node (some 236) (.node (some 491) .nil .nil) .nil)))) (.node (some 283) (.node
  (some 117) (.node (some 300) (.node (some 538) (.node (some 239) .nil .nil) .nil) (.node (some
  333) (.node (some 575) .nil .nil) .nil)) (.node (some 431) (.node (some 155) (.node (some 347)
  .nil .nil) .nil) (.node (some 505) (.node (some 364) .nil .nil) .nil))) (.node (some 391)
  (.node (some 0) (.node (some 350) (.node (some 495) .nil .nil) .nil) (.node (some 249) (.node
  (some 107) .nil .nil) .nil)) (.node (some 283) (.node (some 481) (.node (some 44) .nil .nil)
  .nil) (.node (some 364) (.node (some 619) .nil .nil) .nil)))))) (.node (some 312) (.node (some
  376) (.node (some 504) (.node (some 379) (.node (some 487) (.node (some 379) (.node (some 460)
  .nil .nil) .nil) (.node (some 0) (.node (some 697) .nil .nil) .nil)) (.node (some 271) (.node
  (some 446) (.node (some 39) .nil .nil) .nil) (.node (some 345) (.node (some 203) .nil .nil)
  .nil))) (.node (some 1) (.node (some 396) (.node (some 46) (.node (some 335) .nil .nil) .nil)
  (.node (some 429) (.node (some 671) .nil .nil) .nil)) (.node (some 538) (.node (some 321)
  (.node (some 443) .nil .nil) .nil) (.node (some 37) (.node (some 459) .nil .nil) .nil))))
  (.node (some 251) (.node (some 507) (.node (some 268) (.node (some 507) (.node (some 137) .nil
  .nil) .nil) (.node (some 301) (.node (some 543) .nil .nil) .nil)) (.node (some 399) (.node
  (some 1) (.node (some 315) .nil .nil) .nil) (.node (some 473) (.node (some 331) .nil .nil)
  .nil))) (.node (some 359) (.node (some 524) (.node (some 318) (.node (some 463) .nil .nil)
  .nil) (.node (some 41) (.node (some 75) .nil .nil) .nil)) (.node (some 251) (.node (some 449)
  (.node (some 33) .nil .nil) .nil) (.node (some 332) (.node (some 587) .nil .nil) .nil)))))
  (.node (some 440) (.node (some 164) (.node (some 443) (.node (some 35) (.node (some 443)
  (.node (some 524) .nil .nil) .nil) (.node (some 237) (.node (some 144) .nil .nil) .nil))
  (.node (some 335) (.node (some 510) (.node (some 251) .nil .nil) .nil) (.node (some 409)
  (.node (some 267) .nil .nil) .nil))) (.node (some 295) (.node (some 460) (.node (some 254)
  (.node (some 399) .nil .nil) .nil) (.node (some 493) (.node (some 11) .nil .nil) .nil)) (.node
  (some 39) (.node (some 385) (.node (some 507) .nil .nil) .nil) (.node (some 268) (.node (some
  523) .nil .nil) .nil)))) (.node (some 315) (.node (some 162) (.node (some 332) (.node (some 1)
  (.node (some 271) .nil .nil) .nil) (.node (some 365) (.node (some 607) .nil .nil) .nil))
  (.node (some 463) (.node (some 257) (.node (some 379) .nil .nil) .nil) (.node (some 33) (.node
  (some 395) .nil .nil) .nil))) (.node (some 423) (.node (some 137) (.node (some 382) (.node
  (some 538) .nil .nil) .nil) (.node (some 281) (.node (some 139) .nil .nil) .nil)) (.node (some
  315) (.node (some 513) (.node (some 50) .nil .nil) .nil) (.node (some 396) (.node (some 651)
  .nil .nil) .nil))))))) (.node (some 264) (.node (some 296) (.node (some 360) (.node (some 488)
  (.node (some 364) (.node (some 471) (.node (some 364) (.node (some 444) .nil .nil) .nil)
  (.node (some 1) (.node (some 1) .nil .nil) .nil)) (.node (some 255) (.node (some 430) (.node
  (some 166) .nil .nil) .nil) (.node (some 330) (.node (some 187) .nil .nil) .nil))) (.node
  (some 143) (.node (some 380) (.node (some 1) (.node (some 319) .nil .nil) .nil) (.node (some
  413) (.node (some 655) .nil .nil) .nil)) (.node (some 511) (.node (some 305) (.node (some 427)
  .nil .nil) .nil) (.node (some 23) (.node (some 443) .nil .nil) .nil)))) (.node (some 235)
  (.node (some 491) (.node (some 252) (.node (some 491) (.node (some 0) .nil .nil) .nil) (.node
  (some 285) (.node (some 31) .nil .nil) .nil)) (.node (some 383) (.node (some 1) (.node (some
  299) .nil .nil) .nil) (.node (some 457) (.node (some 315) .nil .nil) .nil))) (.node (some 343)
  (.node (some 508) (.node (some 316) (.node (some 447) .nil .nil) .nil) (.node (some 540)
  (.node (some 59) .nil .nil) .nil)) (.node (some 235) (.node (some 433) (.node (some 38) .nil
  .nil) .nil) (.node (some 316) (.node (some 571) .nil .nil) .nil))))) (.node (some 424) (.node
  (some 112) (.node (some 427) (.node (some 534) (.node (some 427) (.node (some 508) .nil .nil)
  .nil) (.node (some 149) (.node (some 1) .nil .nil) .nil)) (.node (some 319) (.node (some 494)
  (.node (some 235) .nil .nil) .nil) (.node (some 393) (.node (some 251) .nil .nil) .nil)))
  (.node (some 279) (.node (some 444) (.node (some 238) (.node (some 383) .nil .nil) .nil)
  (.node (some 477) (.node (some 1) .nil .nil) .nil)) (.node (some 166) (.node (some 369) (.node
  (some 491) .nil .nil) .nil) (.node (some 252) (.node (some 507) .nil .nil) .nil)))) (.node
  (some 299) (.node (some 111) (.node (some 316) (.node (some 39) (.node (some 255) .nil .nil)
  .nil) (.node (some 349) (.node (some 591) .nil .nil) .nil)) (.node (some 447) (.node (some
  241) (.node (some 364) .nil .nil) .nil) (.node (some 521) (.node (some 379) .nil .nil) .nil)))
  (.node (some 407) (.node (some 0) (.node (some 366) (.node (some 511) .nil .nil) .nil) (.node
  (some 265) (.node (some 123) .nil .nil) .nil)) (.node (some 299) (.node (some 497) (.node
  (some 39) .nil .nil) .nil) (.node (some 380) (.node (some 635) .nil .nil) .nil)))))) (.node
  (some 328) (.node (some 392) (.node (some 520) (.node (some 395) (.node (some 503) (.node
  (some 395) (.node (some 476) .nil .nil) .nil) (.node (some 41) (.node (some 130) .nil .nil)
  .nil)) (.node (some 287) (.node (some 463) (.node (some 131) .nil .nil) .nil) (.node (some
  361) (.node (some 219) .nil .nil) .nil))) (.node (some 247) (.node (some 412) (.node (some
  141) (.node (some 351) .nil .nil) .nil) (.node (some 445) (.node (some 687) .nil .nil) .nil))
  (.node (some 121) (.node (some 337) (.node (some 459) .nil .nil) .nil) (.node (some 1) (.node
  (some 475) .nil .nil) .nil)))) (.node (some 267) (.node (some 523) (.node (some 284) (.node
  (some 523) (.node (some 153) .nil .nil) .nil) (.node (some 317) (.node (some 559) .nil .nil)
  .nil)) (.node (some 415) (.node (some 139) (.node (some 331) .nil .nil) .nil) (.node (some
  489) (.node (some 347) .nil .nil) .nil))) (.node (some 375) (.node (some 122) (.node (some
  334) (.node (some 479) .nil .nil) .nil) (.node (some 233) (.node (some 91) .nil .nil) .nil))
  (.node (some 267) (.node (some 465) (.node (some 1) .nil .nil) .nil) (.node (some 348) (.node
  (some 603) .nil .nil) .nil))))) (.node (some 456) (.node (some 133) (.node (some 459) (.node
  (some 1) (.node (some 459) (.node (some 122) .nil .nil) .nil) (.node (some 253) (.node (some
  1) .nil .nil) .nil)) (.node (some 351) (.node (some 537) (.node (some 267) .nil .nil) .nil)
  (.node (some 425) (.node (some 283) .nil .nil) .nil))) (.node (some 311) (.node (some 476)
  (.node (some 270) (.node (some 415) .nil .nil) .nil) (.node (some 509) (.node (some 27) .nil
  .nil) .nil)) (.node (some 131) (.node (some 401) (.node (some 523) .nil .nil) .nil) (.node
  (some 284) (.node (some 539) .nil .nil) .nil)))) (.node (some 331) (.node (some 35) (.node
  (some 348) (.node (some 0) (.node (some 287) .nil .nil) .nil) (.node (some 381) (.node (some
  623) .nil .nil) .nil)) (.node (some 479) (.node (some 273) (.node (some 395) .nil .nil) .nil)
  (.node (some 1) (.node (some 411) .nil .nil) .nil))) (.node (some 439) (.node (some 153)
  (.node (some 398) (.node (some 121) .nil .nil) .nil) (.node (some 297) (.node (some 155) .nil
  .nil) .nil)) (.node (some 331) (.node (some 540) (.node (some 66) .nil .nil) .nil) (.node
  (some 412) (.node (some 667) .nil .nil) .nil)))))))) (.node (some 240) (.node (some 256)
  (.node (some 288) (.node (some 352) (.node (some 480) (.node (some 355) (.node (some 463)
  (.node (some 355) (.node (some 436) .nil .nil) (.node (some 691) .nil .nil)) (.node (some 109)
  (.node (some 90) .nil .nil) .nil)) (.node (some 247) (.node (some 422) (.node (some 158) .nil
  .nil) .nil) (.node (some 321) (.node (some 179) .nil .nil) .nil))) (.node (some 135) (.node
  (some 372) (.node (some 697) (.node (some 311) .nil .nil) .nil) (.node (some 406) (.node (some
  647) .nil .nil) .nil)) (.node (some 503) (.node (some 297) (.node (some 419) .nil .nil) .nil)
  (.node (some 45) (.node (some 435) .nil .nil) .nil)))) (.node (some 697) (.node (some 483)
  (.node (some 244) (.node (some 483) (.node (some 160) .nil .nil) .nil) (.node (some 277)
  (.node (some 23) .nil .nil) .nil)) (.node (some 375) (.node (some 110) (.node (some 291) .nil
  .nil) .nil) (.node (some 449) (.node (some 307) .nil .nil) .nil))) (.node (some 335) (.node
  (some 500) (.node (some 294) (.node (some 439) .nil .nil) .nil) (.node (some 532) (.node (some
  51) .nil .nil) .nil)) (.node (some 155) (.node (some 425) (.node (some 1) .nil .nil) .nil)
  (.node (some 308) (.node (some 563) .nil .nil) .nil))))) (.node (some 416) (.node (some 126)
  (.node (some 419) (.node (some 526) (.node (some 419) (.node (some 500) .nil .nil) .nil)
  (.node (some 141) (.node (some 154) .nil .nil) .nil)) (.node (some 311) (.node (some 486)
  (.node (some 155) .nil .nil) .nil) (.node (some 385) (.node (some 243) .nil .nil) .nil)))
  (.node (some 271) (.node (some 436) (.node (some 1) (.node (some 375) .nil .nil) .nil) (.node
  (some 469) (.node (some 42) .nil .nil) .nil)) (.node (some 158) (.node (some 361) (.node (some
  483) .nil .nil) .nil) (.node (some 244) (.node (some 499) .nil .nil) .nil)))) (.node (some
  291) (.node (some 125) (.node (some 308) (.node (some 1) (.node (some 247) .nil .nil) .nil)
  (.node (some 341) (.node (some 583) .nil .nil) .nil)) (.node (some 439) (.node (some 233)
  (.node (some 355) .nil .nil) .nil) (.node (some 513) (.node (some 371) .nil .nil) .nil)))
  (.node (some 399) (.node (some 160) (.node (some 359) (.node (some 503) .nil .nil) .nil)
  (.node (some 257) (.node (some 115) .nil .nil) .nil)) (.node (some 291) (.node (some 489)
  (.node (some 1) .nil .nil) .nil) (.node (some 372) (.node (some 627) .nil .nil) .nil))))))
  (.node (some 320) (.node (some 384) (.node (some 512) (.node (some 387) (.node (some 495)
  (.node (some 387) (.node (some 468) .nil .nil) .nil) (.node (some 33) (.node (some 111) .nil
  .nil) .nil)) (.node (some 279) (.node (some 454) (.node (some 697) .nil .nil) .nil) (.node
  (some 353) (.node (some 211) .nil .nil) .nil))) (.node (some 239) (.node (some 404) (.node
  (some 133) (.node (some 343) .nil .nil) .nil) (.node (some 438) (.node (some 679) .nil .nil)
  .nil)) (.node (some 1) (.node (some 330) (.node (some 451) .nil .nil) .nil) (.node (some 45)
  (.node (some 467) .nil .nil) .nil)))) (.node (some 259) (.node (some 515) (.node (some 276)
  (.node (some 515) (.node (some 145) .nil .nil) .nil) (.node (some 309) (.node (some 551) .nil
  .nil) .nil)) (.node (some 407) (.node (some 131) (.node (some 323) .nil .nil) .nil) (.node
  (some 481) (.node (some 339) .nil .nil) .nil))) (.node (some 367) (.node (some 1) (.node (some
  326) (.node (some 471) .nil .nil) .nil) (.node (some 1) (.node (some 83) .nil .nil) .nil))
  (.node (some 259) (.node (some 457) (.node (some 41) .nil .nil) .nil) (.node (some 340) (.node
  (some 595) .nil .nil) .nil))))) (.node (some 448) (.node (some 1) (.node (some 451) (.node
  (some 43) (.node (some 451) (.node (some 1) .nil .nil) .nil) (.node (some 245) (.node (some
  152) .nil .nil) .nil)) (.node (some 343) (.node (some 518) (.node (some 259) .nil .nil) .nil)
  (.node (some 417) (.node (some 275) .nil .nil) .nil))) (.node (some 303) (.node (some 468)
  (.node (some 262) (.node (some 407) .nil .nil) .nil) (.node (some 501) (.node (some 19) .nil
  .nil) .nil)) (.node (some 697) (.node (some 393) (.node (some 515) .nil .nil) .nil) (.node
  (some 276) (.node (some 531) .nil .nil) .nil)))) (.node (some 323) (.node (some 1) (.node
  (some 340) (.node (some 121) (.node (some 279) .nil .nil) .nil) (.node (some 373) (.node (some
  615) .nil .nil) .nil)) (.node (some 471) (.node (some 265) (.node (some 387) .nil .nil) .nil)
  (.node (some 41) (.node (some 403) .nil .nil) .nil))) (.node (some 431) (.node (some 145)
  (.node (some 390) (.node (some 1) .nil .nil) .nil) (.node (some 289) (.node (some 147) .nil
  .nil) .nil)) (.node (some 323) (.node (some 521) (.node (some 58) .nil .nil) .nil) (.node
  (some 404) (.node (some 659) .nil .nil) .nil))))))) (.node (some 272) (.node (some 304) (.node
  (some 368) (.node (some 496) (.node (some 371) (.node (some 479) (.node (some 371) (.node
  (some 452) .nil .nil) .nil) (.node (some 160) (.node (some 39) .nil .nil) .nil)) (.node (some
  263) (.node (some 438) (.node (some 1) .nil .nil) .nil) (.node (some 337) (.node (some 195)
  .nil .nil) .nil))) (.node (some 151) (.node (some 388) (.node (some 38) (.node (some 327) .nil
  .nil) .nil) (.node (some 421) (.node (some 663) .nil .nil) .nil)) (.node (some 519) (.node
  (some 313) (.node (some 435) .nil .nil) .nil) (.node (some 31) (.node (some 451) .nil .nil)
  .nil)))) (.node (some 243) (.node (some 499) (.node (some 260) (.node (some 499) (.node (some
  129) .nil .nil) .nil) (.node (some 293) (.node (some 17) .nil .nil) .nil)) (.node (some 391)
  (.node (some 162) (.node (some 307) .nil .nil) .nil) (.node (some 465) (.node (some 323) .nil
  .nil) .nil))) (.node (some 351) (.node (some 516) (.node (some 310) (.node (some 455) .nil
  .nil) .nil) (.node (some 33) (.node (some 67) .nil .nil) .nil)) (.node (some 243) (.node (some
  441) (.node (some 46) .nil .nil) .nil) (.node (some 324) (.node (some 579) .nil .nil)
  .nil))))) (.node (some 432) (.node (some 1) (.node (some 435) (.node (some 0) (.node (some
  435) (.node (some 516) .nil .nil) .nil) (.node (some 697) (.node (some 136) .nil .nil) .nil))
  (.node (some 327) (.node (some 503) (.node (some 243) .nil .nil) .nil) (.node (some 401)
  (.node (some 259) .nil .nil) .nil))) (.node (some 287) (.node (some 452) (.node (some 246)
  (.node (some 391) .nil .nil) .nil) (.node (some 485) (.node (some 3) .nil .nil) .nil)) (.node
  (some 1) (.node (some 377) (.node (some 499) .nil .nil) .nil) (.node (some 260) (.node (some
  515) .nil .nil) .nil)))) (.node (some 307) (.node (some 1) (.node (some 324) (.node (some 697)
  (.node (some 263) .nil .nil) .nil) (.node (some 357) (.node (some 599) .nil .nil) .nil))
  (.node (some 455) (.node (some 249) (.node (some 371) .nil .nil) .nil) (.node (some 540)
  (.node (some 387) .nil .nil) .nil))) (.node (some 415) (.node (some 129) (.node (some 374)
  (.node (some 519) .nil .nil) .nil) (.node (some 273) (.node (some 131) .nil .nil) .nil))
  (.node (some 307) (.node (some 505) (.node (some 697) .nil .nil) .nil) (.node (some 388)
  (.node (some 643) .nil .nil) .nil)))))) (.node (some 336) (.node (some 400) (.node (some 539)
  (.node (some 403) (.node (some 511) (.node (some 403) (.node (some 484) .nil .nil) .nil)
  (.node (some 1) (.node (some 138) .nil .nil) .nil)) (.node (some 295) (.node (some 470) (.node
  (some 139) .nil .nil) .nil) (.node (some 369) (.node (some 227) .nil .nil) .nil))) (.node
  (some 255) (.node (some 420) (.node (some 149) (.node (some 359) .nil .nil) .nil) (.node (some
  453) (.node (some 695) .nil .nil) .nil)) (.node (some 0) (.node (some 345) (.node (some 467)
  .nil .nil) .nil) (.node (some 1) (.node (some 483) .nil .nil) .nil)))) (.node (some 275)
  (.node (some 0) (.node (some 292) (.node (some 530) (.node (some 1) .nil .nil) .nil) (.node
  (some 325) (.node (some 568) .nil .nil) .nil)) (.node (some 423) (.node (some 147) (.node
  (some 339) .nil .nil) .nil) (.node (some 497) (.node (some 355) .nil .nil) .nil))) (.node
  (some 383) (.node (some 1) (.node (some 343) (.node (some 487) .nil .nil) .nil) (.node (some
  241) (.node (some 99) .nil .nil) .nil)) (.node (some 275) (.node (some 473) (.node (some 36)
  .nil .nil) .nil) (.node (some 356) (.node (some 611) .nil .nil) .nil))))) (.node (some 464)
  (.node (some 141) (.node (some 467) (.node (some 1) (.node (some 467) (.node (some 1) .nil
  .nil) .nil) (.node (some 261) (.node (some 1) .nil .nil) .nil)) (.node (some 359) (.node (some
  116) (.node (some 275) .nil .nil) .nil) (.node (some 433) (.node (some 291) .nil .nil) .nil)))
  (.node (some 319) (.node (some 484) (.node (some 278) (.node (some 423) .nil .nil) .nil)
  (.node (some 517) (.node (some 35) .nil .nil) .nil)) (.node (some 139) (.node (some 409)
  (.node (some 530) .nil .nil) .nil) (.node (some 292) (.node (some 547) .nil .nil) .nil))))
  (.node (some 339) (.node (some 43) (.node (some 356) (.node (some 697) (.node (some 295) .nil
  .nil) .nil) (.node (some 389) (.node (some 631) .nil .nil) .nil)) (.node (some 487) (.node
  (some 281) (.node (some 403) .nil .nil) .nil) (.node (some 18) (.node (some 419) .nil .nil)
  .nil))) (.node (some 447) (.node (some 1) (.node (some 406) (.node (some 0) .nil .nil) .nil)
  (.node (some 305) (.node (some 163) .nil .nil) .nil)) (.node (some 339) (.node (some 1) (.node
  (some 74) .nil .nil) .nil) (.node (some 420) (.node (some 675) .nil .nil) .nil))))))))) (.node
  (some 1) (.node (some 236) (.node (some 252) (.node (some 284) (.node (some 348) (.node (some
  476) (.node (some 351) (.node (some 459) (.node (some 351) (.node (some 432) .nil .nil) (.node
  (some 687) .nil .nil)) (.node (some 127) (.node (some 86) .nil .nil) .nil)) (.node (some 243)
  (.node (some 418) (.node (some 1) .nil .nil) .nil) (.node (some 317) (.node (some 175) .nil
  .nil) .nil))) (.node (some 131) (.node (some 368) (.node (some 163) (.node (some 307) .nil
  .nil) .nil) (.node (some 401) (.node (some 643) .nil .nil) .nil)) (.node (some 499) (.node
  (some 293) (.node (some 415) .nil .nil) .nil) (.node (some 41) (.node (some 431) .nil .nil)
  .nil)))) (.node (some 153) (.node (some 479) (.node (some 240) (.node (some 479) (.node (some
  1) .nil .nil) .nil) (.node (some 273) (.node (some 1) .nil .nil) .nil)) (.node (some 371)
  (.node (some 697) (.node (some 287) .nil .nil) .nil) (.node (some 445) (.node (some 303) .nil
  .nil) .nil))) (.node (some 331) (.node (some 496) (.node (some 290) (.node (some 435) .nil
  .nil) .nil) (.node (some 528) (.node (some 47) .nil .nil) .nil)) (.node (some 151) (.node
  (some 421) (.node (some 0) .nil .nil) .nil) (.node (some 304) (.node (some 559) .nil .nil)
  .nil))))) (.node (some 412) (.node (some 122) (.node (some 415) (.node (some 523) (.node (some
  415) (.node (some 496) .nil .nil) .nil) (.node (some 137) (.node (some 150) .nil .nil) .nil))
  (.node (some 307) (.node (some 482) (.node (some 151) .nil .nil) .nil) (.node (some 381)
  (.node (some 239) .nil .nil) .nil))) (.node (some 267) (.node (some 432) (.node (some 1)
  (.node (some 371) .nil .nil) .nil) (.node (some 465) (.node (some 38) .nil .nil) .nil)) (.node
  (some 1) (.node (some 357) (.node (some 479) .nil .nil) .nil) (.node (some 240) (.node (some
  495) .nil .nil) .nil)))) (.node (some 287) (.node (some 121) (.node (some 304) (.node (some 0)
  (.node (some 243) .nil .nil) .nil) (.node (some 337) (.node (some 579) .nil .nil) .nil))
  (.node (some 435) (.node (some 1) (.node (some 351) .nil .nil) .nil) (.node (some 509) (.node
  (some 367) .nil .nil) .nil))) (.node (some 395) (.node (some 1) (.node (some 354) (.node (some
  499) .nil .nil) .nil) (.node (some 253) (.node (some 111) .nil .nil) .nil)) (.node (some 287)
  (.node (some 485) (.node (some 0) .nil .nil) .nil) (.node (some 368) (.node (some 623) .nil
  .nil) .nil)))))) (.node (some 316) (.node (some 380) (.node (some 508) (.node (some 383)
  (.node (some 491) (.node (some 383) (.node (some 464) .nil .nil) .nil) (.node (some 1) (.node
  (some 1) .nil .nil) .nil)) (.node (some 275) (.node (some 450) (.node (some 43) .nil .nil)
  .nil) (.node (some 349) (.node (some 207) .nil .nil) .nil))) (.node (some 235) (.node (some
  400) (.node (some 129) (.node (some 339) .nil .nil) .nil) (.node (some 433) (.node (some 675)
  .nil .nil) .nil)) (.node (some 0) (.node (some 325) (.node (some 447) .nil .nil) .nil) (.node
  (some 41) (.node (some 463) .nil .nil) .nil)))) (.node (some 255) (.node (some 511) (.node
  (some 272) (.node (some 511) (.node (some 141) .nil .nil) .nil) (.node (some 305) (.node (some
  547) .nil .nil) .nil)) (.node (some 403) (.node (some 1) (.node (some 319) .nil .nil) .nil)
  (.node (some 477) (.node (some 335) .nil .nil) .nil))) (.node (some 364) (.node (some 539)
  (.node (some 322) (.node (some 467) .nil .nil) .nil) (.node (some 45) (.node (some 79) .nil
  .nil) .nil)) (.node (some 255) (.node (some 453) (.node (some 37) .nil .nil) .nil) (.node
  (some 336) (.node (some 591) .nil .nil) .nil))))) (.node (some 444) (.node (some 0) (.node
  (some 447) (.node (some 39) (.node (some 447) (.node (some 539) .nil .nil) .nil) (.node (some
  241) (.node (some 148) .nil .nil) .nil)) (.node (some 339) (.node (some 514) (.node (some 255)
  .nil .nil) .nil) (.node (some 413) (.node (some 271) .nil .nil) .nil))) (.node (some 299)
  (.node (some 464) (.node (some 258) (.node (some 403) .nil .nil) .nil) (.node (some 497)
  (.node (some 15) .nil .nil) .nil)) (.node (some 43) (.node (some 389) (.node (some 511) .nil
  .nil) .nil) (.node (some 272) (.node (some 527) .nil .nil) .nil)))) (.node (some 319) (.node
  (some 166) (.node (some 336) (.node (some 117) (.node (some 275) .nil .nil) .nil) (.node (some
  369) (.node (some 611) .nil .nil) .nil)) (.node (some 467) (.node (some 261) (.node (some 383)
  .nil .nil) .nil) (.node (some 37) (.node (some 399) .nil .nil) .nil))) (.node (some 427)
  (.node (some 141) (.node (some 386) (.node (some 0) .nil .nil) .nil) (.node (some 285) (.node
  (some 143) .nil .nil) .nil)) (.node (some 319) (.node (some 517) (.node (some 54) .nil .nil)
  .nil) (.node (some 400) (.node (some 655) .nil .nil) .nil))))))) (.node (some 268) (.node
  (some 300) (.node (some 364) (.node (some 492) (.node (some 367) (.node (some 475) (.node
  (some 367) (.node (some 448) .nil .nil) .nil) (.node (some 1) (.node (some 35) .nil .nil)
  .nil)) (.node (some 259) (.node (some 434) (.node (some 1) .nil .nil) .nil) (.node (some 333)
  (.node (some 191) .nil .nil) .nil))) (.node (some 147) (.node (some 384) (.node (some 34)
  (.node (some 323) .nil .nil) .nil) (.node (some 417) (.node (some 659) .nil .nil) .nil))
  (.node (some 515) (.node (some 309) (.node (some 431) .nil .nil) .nil) (.node (some 27) (.node
  (some 447) .nil .nil) .nil)))) (.node (some 239) (.node (some 495) (.node (some 256) (.node
  (some 495) (.node (some 1) .nil .nil) .nil) (.node (some 289) (.node (some 13) .nil .nil)
  .nil)) (.node (some 387) (.node (some 158) (.node (some 303) .nil .nil) .nil) (.node (some
  461) (.node (some 319) .nil .nil) .nil))) (.node (some 347) (.node (some 512) (.node (some
  316) (.node (some 451) .nil .nil) .nil) (.node (some 1) (.node (some 63) .nil .nil) .nil))
  (.node (some 239) (.node (some 438) (.node (some 42) .nil .nil) .nil) (.node (some 320) (.node
  (some 575) .nil .nil) .nil))))) (.node (some 428) (.node (some 0) (.node (some 431) (.node
  (some 538) (.node (some 431) (.node (some 512) .nil .nil) .nil) (.node (some 153) (.node (some
  132) .nil .nil) .nil)) (.node (some 323) (.node (some 498) (.node (some 239) .nil .nil) .nil)
  (.node (some 397) (.node (some 255) .nil .nil) .nil))) (.node (some 283) (.node (some 448)
  (.node (some 242) (.node (some 387) .nil .nil) .nil) (.node (some 481) (.node (some 1) .nil
  .nil) .nil)) (.node (some 1) (.node (some 373) (.node (some 495) .nil .nil) .nil) (.node (some
  256) (.node (some 511) .nil .nil) .nil)))) (.node (some 303) (.node (some 697) (.node (some
  320) (.node (some 43) (.node (some 259) .nil .nil) .nil) (.node (some 353) (.node (some 595)
  .nil .nil) .nil)) (.node (some 451) (.node (some 245) (.node (some 367) .nil .nil) .nil)
  (.node (some 524) (.node (some 383) .nil .nil) .nil))) (.node (some 411) (.node (some 1)
  (.node (some 370) (.node (some 515) .nil .nil) .nil) (.node (some 269) (.node (some 127) .nil
  .nil) .nil)) (.node (some 303) (.node (some 501) (.node (some 43) .nil .nil) .nil) (.node
  (some 384) (.node (some 639) .nil .nil) .nil)))))) (.node (some 332) (.node (some 396) (.node
  (some 524) (.node (some 399) (.node (some 507) (.node (some 399) (.node (some 480) .nil .nil)
  .nil) (.node (some 45) (.node (some 134) .nil .nil) .nil)) (.node (some 291) (.node (some 466)
  (.node (some 135) .nil .nil) .nil) (.node (some 365) (.node (some 223) .nil .nil) .nil)))
  (.node (some 251) (.node (some 416) (.node (some 145) (.node (some 355) .nil .nil) .nil)
  (.node (some 449) (.node (some 691) .nil .nil) .nil)) (.node (some 125) (.node (some 341)
  (.node (some 463) .nil .nil) .nil) (.node (some 1) (.node (some 479) .nil .nil) .nil))))
  (.node (some 271) (.node (some 538) (.node (some 288) (.node (some 526) (.node (some 697) .nil
  .nil) .nil) (.node (some 321) (.node (some 563) .nil .nil) .nil)) (.node (some 419) (.node
  (some 143) (.node (some 335) .nil .nil) .nil) (.node (some 493) (.node (some 351) .nil .nil)
  .nil))) (.node (some 379) (.node (some 126) (.node (some 338) (.node (some 483) .nil .nil)
  .nil) (.node (some 237) (.node (some 95) .nil .nil) .nil)) (.node (some 271) (.node (some 469)
  (.node (some 1) .nil .nil) .nil) (.node (some 352) (.node (some 607) .nil .nil) .nil)))))
  (.node (some 460) (.node (some 137) (.node (some 463) (.node (some 1) (.node (some 463) (.node
  (some 126) .nil .nil) .nil) (.node (some 257) (.node (some 1) .nil .nil) .nil)) (.node (some
  355) (.node (some 697) (.node (some 271) .nil .nil) .nil) (.node (some 429) (.node (some 287)
  .nil .nil) .nil))) (.node (some 315) (.node (some 480) (.node (some 274) (.node (some 419)
  .nil .nil) .nil) (.node (some 513) (.node (some 31) .nil .nil) .nil)) (.node (some 135) (.node
  (some 406) (.node (some 526) .nil .nil) .nil) (.node (some 288) (.node (some 543) .nil .nil)
  .nil)))) (.node (some 335) (.node (some 39) (.node (some 352) (.node (some 111) (.node (some
  291) .nil .nil) .nil) (.node (some 385) (.node (some 627) .nil .nil) .nil)) (.node (some 483)
  (.node (some 277) (.node (some 399) .nil .nil) .nil) (.node (some 14) (.node (some 415) .nil
  .nil) .nil))) (.node (some 443) (.node (some 697) (.node (some 402) (.node (some 125) .nil
  .nil) .nil) (.node (some 301) (.node (some 159) .nil .nil) .nil)) (.node (some 335) (.node
  (some 1) (.node (some 70) .nil .nil) .nil) (.node (some 416) (.node (some 671) .nil .nil)
  .nil)))))))) (.node (some 244) (.node (some 260) (.node (some 292) (.node (some 356) (.node
  (some 484) (.node (some 359) (.node (some 467) (.node (some 359) (.node (some 440) .nil .nil)
  (.node (some 695) .nil .nil)) (.node (some 113) (.node (some 94) .nil .nil) .nil)) (.node
  (some 251) (.node (some 426) (.node (some 162) .nil .nil) .nil) (.node (some 325) (.node (some
  183) .nil .nil) .nil))) (.node (some 139) (.node (some 376) (.node (some 1) (.node (some 315)
  .nil .nil) .nil) (.node (some 409) (.node (some 651) .nil .nil) .nil)) (.node (some 507)
  (.node (some 301) (.node (some 423) .nil .nil) .nil) (.node (some 1) (.node (some 439) .nil
  .nil) .nil)))) (.node (some 1) (.node (some 487) (.node (some 248) (.node (some 487) (.node
  (some 164) .nil .nil) .nil) (.node (some 281) (.node (some 27) .nil .nil) .nil)) (.node (some
  379) (.node (some 114) (.node (some 295) .nil .nil) .nil) (.node (some 453) (.node (some 311)
  .nil .nil) .nil))) (.node (some 339) (.node (some 504) (.node (some 298) (.node (some 443)
  .nil .nil) .nil) (.node (some 536) (.node (some 55) .nil .nil) .nil)) (.node (some 1) (.node
  (some 429) (.node (some 34) .nil .nil) .nil) (.node (some 312) (.node (some 568) .nil .nil)
  .nil))))) (.node (some 420) (.node (some 1) (.node (some 423) (.node (some 530) (.node (some
  423) (.node (some 504) .nil .nil) .nil) (.node (some 145) (.node (some 0) .nil .nil) .nil))
  (.node (some 315) (.node (some 490) (.node (some 1) .nil .nil) .nil) (.node (some 389) (.node
  (some 247) .nil .nil) .nil))) (.node (some 275) (.node (some 440) (.node (some 234) (.node
  (some 379) .nil .nil) .nil) (.node (some 473) (.node (some 46) .nil .nil) .nil)) (.node (some
  162) (.node (some 365) (.node (some 487) .nil .nil) .nil) (.node (some 248) (.node (some 503)
  .nil .nil) .nil)))) (.node (some 295) (.node (some 0) (.node (some 312) (.node (some 35)
  (.node (some 251) .nil .nil) .nil) (.node (some 345) (.node (some 587) .nil .nil) .nil))
  (.node (some 443) (.node (some 237) (.node (some 359) .nil .nil) .nil) (.node (some 517)
  (.node (some 375) .nil .nil) .nil))) (.node (some 403) (.node (some 164) (.node (some 362)
  (.node (some 507) .nil .nil) .nil) (.node (some 261) (.node (some 119) .nil .nil) .nil))
  (.node (some 295) (.node (some 493) (.node (some 35) .nil .nil) .nil) (.node (some 376) (.node
  (some 631) .nil .nil) .nil)))))) (.node (some 324) (.node (some 388) (.node (some 516) (.node
  (some 391) (.node (some 499) (.node (some 391) (.node (some 472) .nil .nil) .nil) (.node (some
  37) (.node (some 697) .nil .nil) .nil)) (.node (some 283) (.node (some 458) (.node (some 1)
  .nil .nil) .nil) (.node (some 357) (.node (some 215) .nil .nil) .nil))) (.node (some 243)
  (.node (some 408) (.node (some 137) (.node (some 347) .nil .nil) .nil) (.node (some 441)
  (.node (some 683) .nil .nil) .nil)) (.node (some 117) (.node (some 333) (.node (some 455) .nil
  .nil) .nil) (.node (some 1) (.node (some 471) .nil .nil) .nil)))) (.node (some 263) (.node
  (some 519) (.node (some 280) (.node (some 519) (.node (some 149) .nil .nil) .nil) (.node (some
  313) (.node (some 555) .nil .nil) .nil)) (.node (some 411) (.node (some 135) (.node (some 327)
  .nil .nil) .nil) (.node (some 485) (.node (some 343) .nil .nil) .nil))) (.node (some 371)
  (.node (some 118) (.node (some 330) (.node (some 475) .nil .nil) .nil) (.node (some 1) (.node
  (some 87) .nil .nil) .nil)) (.node (some 263) (.node (some 461) (.node (some 45) .nil .nil)
  .nil) (.node (some 344) (.node (some 599) .nil .nil) .nil))))) (.node (some 452) (.node (some
  129) (.node (some 455) (.node (some 697) (.node (some 455) (.node (some 118) .nil .nil) .nil)
  (.node (some 249) (.node (some 156) .nil .nil) .nil)) (.node (some 347) (.node (some 522)
  (.node (some 263) .nil .nil) .nil) (.node (some 421) (.node (some 279) .nil .nil) .nil)))
  (.node (some 307) (.node (some 472) (.node (some 266) (.node (some 411) .nil .nil) .nil)
  (.node (some 505) (.node (some 23) .nil .nil) .nil)) (.node (some 1) (.node (some 397) (.node
  (some 519) .nil .nil) .nil) (.node (some 280) (.node (some 535) .nil .nil) .nil)))) (.node
  (some 327) (.node (some 1) (.node (some 344) (.node (some 125) (.node (some 283) .nil .nil)
  .nil) (.node (some 377) (.node (some 619) .nil .nil) .nil)) (.node (some 475) (.node (some
  269) (.node (some 391) .nil .nil) .nil) (.node (some 45) (.node (some 407) .nil .nil) .nil)))
  (.node (some 435) (.node (some 149) (.node (some 394) (.node (some 117) .nil .nil) .nil)
  (.node (some 293) (.node (some 151) .nil .nil) .nil)) (.node (some 327) (.node (some 524)
  (.node (some 62) .nil .nil) .nil) (.node (some 408) (.node (some 663) .nil .nil) .nil)))))))
  (.node (some 276) (.node (some 308) (.node (some 372) (.node (some 500) (.node (some 375)
  (.node (some 483) (.node (some 375) (.node (some 456) .nil .nil) .nil) (.node (some 164)
  (.node (some 43) .nil .nil) .nil)) (.node (some 267) (.node (some 442) (.node (some 35) .nil
  .nil) .nil) (.node (some 341) (.node (some 199) .nil .nil) .nil))) (.node (some 155) (.node
  (some 392) (.node (some 42) (.node (some 331) .nil .nil) .nil) (.node (some 425) (.node (some
  667) .nil .nil) .nil)) (.node (some 523) (.node (some 317) (.node (some 439) .nil .nil) .nil)
  (.node (some 33) (.node (some 455) .nil .nil) .nil)))) (.node (some 247) (.node (some 503)
  (.node (some 264) (.node (some 503) (.node (some 133) .nil .nil) .nil) (.node (some 297)
  (.node (some 1) .nil .nil) .nil)) (.node (some 395) (.node (some 166) (.node (some 311) .nil
  .nil) .nil) (.node (some 469) (.node (some 327) .nil .nil) .nil))) (.node (some 355) (.node
  (some 520) (.node (some 314) (.node (some 459) .nil .nil) .nil) (.node (some 37) (.node (some
  71) .nil .nil) .nil)) (.node (some 247) (.node (some 445) (.node (some 1) .nil .nil) .nil)
  (.node (some 328) (.node (some 583) .nil .nil) .nil))))) (.node (some 436) (.node (some 160)
  (.node (some 439) (.node (some 1) (.node (some 439) (.node (some 520) .nil .nil) .nil) (.node
  (some 233) (.node (some 141) .nil .nil) .nil)) (.node (some 331) (.node (some 506) (.node
  (some 247) .nil .nil) .nil) (.node (some 406) (.node (some 263) .nil .nil) .nil))) (.node
  (some 291) (.node (some 456) (.node (some 250) (.node (some 395) .nil .nil) .nil) (.node (some
  489) (.node (some 7) .nil .nil) .nil)) (.node (some 35) (.node (some 381) (.node (some 503)
  .nil .nil) .nil) (.node (some 264) (.node (some 519) .nil .nil) .nil)))) (.node (some 311)
  (.node (some 158) (.node (some 328) (.node (some 1) (.node (some 267) .nil .nil) .nil) (.node
  (some 361) (.node (some 603) .nil .nil) .nil)) (.node (some 459) (.node (some 253) (.node
  (some 375) .nil .nil) .nil) (.node (some 1) (.node (some 391) .nil .nil) .nil))) (.node (some
  419) (.node (some 133) (.node (some 378) (.node (some 523) .nil .nil) .nil) (.node (some 277)
  (.node (some 135) .nil .nil) .nil)) (.node (some 311) (.node (some 509) (.node (some 1) .nil
  .nil) .nil) (.node (some 392) (.node (some 647) .nil .nil) .nil)))))) (.node (some 340) (.node
  (some 404) (.node (some 1) (.node (some 407) (.node (some 515) (.node (some 407) (.node (some
  488) .nil .nil) .nil) (.node (some 129) (.node (some 142) .nil .nil) .nil)) (.node (some 299)
  (.node (some 474) (.node (some 143) .nil .nil) .nil) (.node (some 373) (.node (some 231) .nil
  .nil) .nil))) (.node (some 259) (.node (some 424) (.node (some 153) (.node (some 364) .nil
  .nil) .nil) (.node (some 457) (.node (some 1) .nil .nil) .nil)) (.node (some 111) (.node (some
  349) (.node (some 471) .nil .nil) .nil) (.node (some 1) (.node (some 487) .nil .nil) .nil))))
  (.node (some 279) (.node (some 1) (.node (some 296) (.node (some 534) (.node (some 235) .nil
  .nil) .nil) (.node (some 330) (.node (some 571) .nil .nil) .nil)) (.node (some 427) (.node
  (some 151) (.node (some 343) .nil .nil) .nil) (.node (some 501) (.node (some 359) .nil .nil)
  .nil))) (.node (some 387) (.node (some 112) (.node (some 346) (.node (some 491) .nil .nil)
  .nil) (.node (some 245) (.node (some 103) .nil .nil) .nil)) (.node (some 279) (.node (some
  477) (.node (some 40) .nil .nil) .nil) (.node (some 360) (.node (some 615) .nil .nil)
  .nil))))) (.node (some 468) (.node (some 145) (.node (some 471) (.node (some 1) (.node (some
  471) (.node (some 112) .nil .nil) .nil) (.node (some 265) (.node (some 1) .nil .nil) .nil))
  (.node (some 364) (.node (some 120) (.node (some 279) .nil .nil) .nil) (.node (some 438)
  (.node (some 295) .nil .nil) .nil))) (.node (some 323) (.node (some 488) (.node (some 282)
  (.node (some 427) .nil .nil) .nil) (.node (some 521) (.node (some 39) .nil .nil) .nil)) (.node
  (some 143) (.node (some 413) (.node (some 534) .nil .nil) .nil) (.node (some 296) (.node (some
  551) .nil .nil) .nil)))) (.node (some 343) (.node (some 697) (.node (some 360) (.node (some 1)
  (.node (some 299) .nil .nil) .nil) (.node (some 393) (.node (some 635) .nil .nil) .nil))
  (.node (some 491) (.node (some 285) (.node (some 407) .nil .nil) .nil) (.node (some 33) (.node
  (some 423) .nil .nil) .nil))) (.node (some 451) (.node (some 235) (.node (some 410) (.node
  (some 111) .nil .nil) .nil) (.node (some 309) (.node (some 167) .nil .nil) .nil)) (.node (some
  343) (.node (some 119) (.node (some 78) .nil .nil) .nil) (.node (some 424) (.node (some 679)
  .nil .nil) .nil))))))))))))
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
theorem cls_chunk61 : (List.range' 6100 61).all cls = true := by cls_chunk

theorem cls_chunk_all (p : Nat) (hp : p < 6161) : cls p = true := by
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
  exact List.all_eq_true.1 cls_chunk61 p (hmem 6100 61 (by omega) (by omega))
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
  [(4, 313), (319, 354), (377, 377), (397, 694), (700, 740), (783, 783), (873, 873), (877, 877),
   (900, 900), (913, 913), (929, 929), (934, 934), (976, 976), (1008, 1008), (1033, 1033),
   (1073, 1073), (1138, 1445), (1451, 1486), (1509, 1509), (1529, 1826), (1832, 1872), (1915,
   1915), (2005, 2005), (2009, 2009), (2032, 2032), (2045, 2045), (2061, 2061), (2066, 2066),
   (2108, 2108), (2140, 2140), (2165, 2165), (2205, 2205), (2270, 2311), (2353, 2353), (2373,
   2675), (2681, 2716), (2739, 2739), (2759, 3056), (3062, 3102), (3145, 3145), (3235, 3235),
   (3239, 3239), (3262, 3262), (3275, 3275), (3291, 3291), (3296, 3296), (3338, 3338), (3370,
   3370), (3395, 3395), (3435, 3435), (3500, 3800), (3889, 4197), (4203, 4238), (4261, 4261),
   (4281, 4578), (4584, 4624), (4667, 4667), (4757, 4757), (4761, 4761), (4784, 4784), (4797,
   4797), (4813, 4813), (4818, 4818), (4860, 4860), (4892, 4892), (4917, 4917), (4957, 4957),
   (5100, 5100), (5113, 5113), (5129, 5129), (5180, 5180), (5214, 5214), (5243, 5262), (5306,
   5306), (5311, 5311), (5353, 5353), (5376, 5376), (5389, 5389), (5403, 5403), (5523, 5523),
   (5536, 5536), (5552, 5552), (5603, 5603), (5641, 5641), (5671, 5671), (5765, 5765), (5769,
   5769), (5792, 5792), (5805, 5805), (5821, 5821), (5826, 5826), (5868, 5868), (5900, 5900),
   (5925, 5925), (5965, 5965), (6030, 6030), (6035, 6035), (6077, 6077), (6100, 6100), (6113,
   6113), (6127, 6127)]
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
theorem hand_chunk61 : (List.range' 6100 61).all handAt = true := by hand_chunk

theorem hand_chunk_all (p : Nat) (hp : p < 6161) : handAt p = true := by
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
  exact List.all_eq_true.1 hand_chunk61 p (hmem 6100 61 (by omega) (by omega))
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
  [(88, 88), (92, 92), (115, 115), (128, 128), (144, 144), (149, 149), (191, 191), (223, 223),
   (248, 248), (288, 288), (360, 395), (469, 469), (473, 473), (496, 496), (509, 509), (525,
   525), (530, 530), (572, 572), (604, 604), (629, 629), (669, 669), (746, 754), (770, 770),
   (783, 783), (873, 873), (877, 877), (900, 900), (913, 913), (929, 929), (934, 934), (976,
   976), (1008, 1008), (1033, 1033), (1073, 1073), (1117, 1122), (1220, 1220), (1224, 1224),
   (1247, 1247), (1260, 1260), (1276, 1276), (1281, 1281), (1323, 1323), (1355, 1355), (1380,
   1380), (1420, 1420), (1492, 1527), (1601, 1601), (1605, 1605), (1628, 1628), (1641, 1641),
   (1657, 1657), (1662, 1662), (1704, 1704), (1736, 1736), (1761, 1761), (1801, 1801), (1878,
   1886), (1902, 1902), (1915, 1915), (2005, 2005), (2009, 2009), (2032, 2032), (2045, 2045),
   (2061, 2061), (2066, 2066), (2108, 2108), (2140, 2140), (2165, 2165), (2205, 2205), (2249,
   2254), (2317, 2327), (2353, 2353), (2450, 2450), (2454, 2454), (2477, 2477), (2490, 2490),
   (2506, 2506), (2511, 2511), (2553, 2553), (2585, 2585), (2610, 2610), (2650, 2650), (2722,
   2757), (2831, 2831), (2835, 2835), (2858, 2858), (2871, 2871), (2887, 2887), (2892, 2892),
   (2934, 2934), (2966, 2966), (2991, 2991), (3031, 3031), (3108, 3116), (3132, 3132), (3145,
   3145), (3235, 3235), (3239, 3239), (3262, 3262), (3275, 3275), (3291, 3291), (3296, 3296),
   (3338, 3338), (3370, 3370), (3395, 3395), (3435, 3435), (3479, 3484), (3575, 3575), (3579,
   3579), (3602, 3602), (3615, 3615), (3631, 3631), (3636, 3636), (3678, 3678), (3710, 3710),
   (3735, 3735), (3775, 3775), (3806, 3812), (3828, 3840), (3972, 3972), (3976, 3976), (3999,
   3999), (4012, 4012), (4028, 4028), (4033, 4033), (4075, 4075), (4107, 4107), (4132, 4132),
   (4172, 4172), (4244, 4279), (4353, 4353), (4357, 4357), (4380, 4380), (4393, 4393), (4409,
   4409), (4414, 4414), (4456, 4456), (4488, 4488), (4513, 4513), (4553, 4553), (4630, 4638),
   (4654, 4654), (4667, 4667), (4757, 4757), (4761, 4761), (4784, 4784), (4797, 4797), (4813,
   4813), (4818, 4818), (4860, 4860), (4892, 4892), (4917, 4917), (4957, 4957), (5001, 5007),
   (5023, 5028), (5044, 5049), (5065, 5070), (5086, 5142), (5180, 5180), (5214, 5214), (5236,
   5241), (5306, 5306), (5311, 5311), (5353, 5353), (5376, 5376), (5389, 5389), (5403, 5403),
   (5523, 5523), (5536, 5536), (5552, 5552), (5603, 5603), (5641, 5641), (5671, 5671), (5765,
   5765), (5769, 5769), (5792, 5792), (5805, 5805), (5821, 5821), (5826, 5826), (5868, 5868),
   (5900, 5900), (5925, 5925), (5965, 5965), (6030, 6030), (6035, 6035), (6077, 6077), (6100,
   6100), (6113, 6113), (6127, 6127)]
def useR : List (Nat × Nat) :=
  [(88, 88), (92, 92), (115, 115), (128, 128), (144, 144), (149, 149), (191, 191), (223, 223),
   (248, 248), (288, 288), (363, 364), (377, 377), (469, 469), (473, 473), (496, 496), (509,
   509), (525, 525), (530, 530), (572, 572), (604, 604), (629, 629), (669, 669), (749, 754),
   (770, 770), (783, 783), (873, 873), (877, 877), (900, 900), (913, 913), (929, 929), (934,
   934), (976, 976), (1008, 1008), (1033, 1033), (1073, 1073), (1118, 1122), (1220, 1220),
   (1224, 1224), (1247, 1247), (1260, 1260), (1276, 1276), (1281, 1281), (1323, 1323), (1355,
   1355), (1380, 1380), (1420, 1420), (1495, 1496), (1509, 1509), (1601, 1601), (1605, 1605),
   (1628, 1628), (1641, 1641), (1657, 1657), (1662, 1662), (1704, 1704), (1736, 1736), (1761,
   1761), (1801, 1801), (1881, 1886), (1902, 1902), (1915, 1915), (2005, 2005), (2009, 2009),
   (2032, 2032), (2045, 2045), (2061, 2061), (2066, 2066), (2108, 2108), (2140, 2140), (2165,
   2165), (2205, 2205), (2250, 2254), (2320, 2327), (2353, 2353), (2450, 2450), (2454, 2454),
   (2477, 2477), (2490, 2490), (2506, 2506), (2511, 2511), (2553, 2553), (2585, 2585), (2610,
   2610), (2650, 2650), (2725, 2726), (2739, 2739), (2831, 2831), (2835, 2835), (2858, 2858),
   (2871, 2871), (2887, 2887), (2892, 2892), (2934, 2934), (2966, 2966), (2991, 2991), (3031,
   3031), (3111, 3116), (3132, 3132), (3145, 3145), (3235, 3235), (3239, 3239), (3262, 3262),
   (3275, 3275), (3291, 3291), (3296, 3296), (3338, 3338), (3370, 3370), (3395, 3395), (3435,
   3435), (3480, 3484), (3575, 3575), (3579, 3579), (3602, 3602), (3615, 3615), (3631, 3631),
   (3636, 3636), (3678, 3678), (3710, 3710), (3735, 3735), (3775, 3775), (3972, 3972), (3976,
   3976), (3999, 3999), (4012, 4012), (4028, 4028), (4033, 4033), (4075, 4075), (4107, 4107),
   (4132, 4132), (4172, 4172), (4247, 4248), (4261, 4261), (4353, 4353), (4357, 4357), (4380,
   4380), (4393, 4393), (4409, 4409), (4414, 4414), (4456, 4456), (4488, 4488), (4513, 4513),
   (4553, 4553), (4633, 4638), (4654, 4654), (4667, 4667), (4757, 4757), (4761, 4761), (4784,
   4784), (4797, 4797), (4813, 4813), (4818, 4818), (4860, 4860), (4892, 4892), (4917, 4917),
   (4957, 4957), (5002, 5007), (5023, 5028), (5044, 5049), (5065, 5070), (5086, 5142), (5180,
   5180), (5214, 5214), (5306, 5306), (5311, 5311), (5353, 5353), (5376, 5376), (5389, 5389),
   (5403, 5403), (5523, 5523), (5536, 5536), (5552, 5552), (5603, 5603), (5641, 5641), (5671,
   5671), (5765, 5765), (5769, 5769), (5792, 5792), (5805, 5805), (5821, 5821), (5826, 5826),
   (5868, 5868), (5900, 5900), (5925, 5925), (5965, 5965), (6030, 6030), (6035, 6035), (6077,
   6077), (6100, 6100), (6113, 6113), (6127, 6127)]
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
theorem cv_chunk61 : (List.range' 6100 61).all cvAt = true := by cv_chunk

theorem cv_chunk_all (p : Nat) (hp : p < 6161) : cvAt p = true := by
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
  exact List.all_eq_true.1 cv_chunk61 p (hmem 6100 61 (by omega) (by omega))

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
theorem use_chunk61 : (List.range' 6100 61).all useAt = true := by use_chunk

theorem use_chunk_all (p : Nat) (hp : p < 6161) : useAt p = true := by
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
  exact List.all_eq_true.1 use_chunk61 p (hmem 6100 61 (by omega) (by omega))
-- END usechunks

/-! ## sys_getcwd's use

`cwdR`: the places entered only by the assignment `cwd = hv`
(`fscontext_cwd`'s answer is the hand's vnode), or from one another
by an instruction that assigns neither. The use (`vfs_path_of`: the
`choose` of its result) is one of them and stands where vnode.lean's
program is at its loop's top (`paths_ok`). -/

-- BEGIN cwd
def cwdR : List (Nat × Nat) :=
  [(88, 88), (92, 92), (115, 115), (128, 128), (144, 144), (149, 149), (191, 191), (223, 223),
   (248, 248), (288, 288), (377, 377), (469, 469), (473, 473), (496, 496), (509, 509), (525,
   525), (530, 530), (572, 572), (604, 604), (629, 629), (669, 669), (783, 783), (873, 873),
   (877, 877), (900, 900), (913, 913), (929, 929), (934, 934), (976, 976), (1008, 1008),
   (1033, 1033), (1073, 1073), (1220, 1220), (1224, 1224), (1247, 1247), (1260, 1260), (1276,
   1276), (1281, 1281), (1323, 1323), (1355, 1355), (1380, 1380), (1420, 1420), (1509, 1509),
   (1601, 1601), (1605, 1605), (1628, 1628), (1641, 1641), (1657, 1657), (1662, 1662), (1704,
   1704), (1736, 1736), (1761, 1761), (1801, 1801), (1915, 1915), (2005, 2005), (2009, 2009),
   (2032, 2032), (2045, 2045), (2061, 2061), (2066, 2066), (2108, 2108), (2140, 2140), (2165,
   2165), (2205, 2205), (2353, 2353), (2450, 2450), (2454, 2454), (2477, 2477), (2490, 2490),
   (2506, 2506), (2511, 2511), (2553, 2553), (2585, 2585), (2610, 2610), (2650, 2650), (2739,
   2739), (2831, 2831), (2835, 2835), (2858, 2858), (2871, 2871), (2887, 2887), (2892, 2892),
   (2934, 2934), (2966, 2966), (2991, 2991), (3031, 3031), (3145, 3145), (3235, 3235), (3239,
   3239), (3262, 3262), (3275, 3275), (3291, 3291), (3296, 3296), (3338, 3338), (3370, 3370),
   (3395, 3395), (3435, 3435), (3575, 3575), (3579, 3579), (3602, 3602), (3615, 3615), (3631,
   3631), (3636, 3636), (3678, 3678), (3710, 3710), (3735, 3735), (3775, 3775), (3972, 3972),
   (3976, 3976), (3999, 3999), (4012, 4012), (4028, 4028), (4033, 4033), (4075, 4075), (4107,
   4107), (4132, 4132), (4172, 4172), (4261, 4261), (4353, 4353), (4357, 4357), (4380, 4380),
   (4393, 4393), (4409, 4409), (4414, 4414), (4456, 4456), (4488, 4488), (4513, 4513), (4553,
   4553), (4667, 4667), (4757, 4757), (4761, 4761), (4784, 4784), (4797, 4797), (4813, 4813),
   (4818, 4818), (4860, 4860), (4892, 4892), (4917, 4917), (4957, 4957), (5100, 5100), (5113,
   5113), (5129, 5129), (5180, 5180), (5214, 5214), (5279, 5443), (5523, 5523), (5536, 5536),
   (5552, 5552), (5603, 5603), (5641, 5641), (5671, 5671), (5765, 5765), (5769, 5769), (5792,
   5792), (5805, 5805), (5821, 5821), (5826, 5826), (5868, 5868), (5900, 5900), (5925, 5925),
   (5965, 5965), (6030, 6030), (6035, 6035), (6077, 6077), (6100, 6100), (6113, 6113), (6127,
   6127)]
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
theorem cwd_chunk61 : (List.range' 6100 61).all cwdAt = true := by cwd_chunk

theorem cwd_chunk_all (p : Nat) (hp : p < 6161) : cwdAt p = true := by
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
  exact List.all_eq_true.1 cwd_chunk61 p (hmem 6100 61 (by omega) (by omega))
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
