-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vcount_model
import files.vnode_gauge
import files.fscontext_gauge

/-!
# files/vcount.lean

A vnode's count as one theorem of one program (files/INVARIANTS.md,
"References"; PLAN.md, the proof backlog). files/fscontext.lean proves
the filesystem contexts' share of the count and files/vnode.lean the
open files', the mounts' and the path walk's, each over a program of
its own in which the other's references are a number: "what the
callers hold" there, the word `ext` here. This module joins them.

The program (`test`): every CPU, forever, runs a round of
vnode.lean's test or a round of fscontext.lean's, as it chooses, the
two rounds taken from those modules' own statements (`bodyOf`), so
every operation of vnode.c and of fscontext.c is in it, and the vnode
in a CPU's hand (`hv`, the one local the two share by design) passes
from one to the other: a walk's result becomes a context's current
directory, a context's root is opened or mounted on. The one
instruction that is this module's own clears `f`, which fscontext
uses for a vnode and vnode for a file.

The proof re-proves nothing of either module. Each module's invariant
is stated of its *view* of a joined state (`piV`, `piF`): a CPU
inside the other module's round is seen parked at the loop's top
(`viewV`, `viewF`), holding what it holds for this module (its file;
its share of a context) and nothing of the other's; and the
references the other module accounts for are counted where this
module's equation has room for references it does not look at: the
contexts' words and what CPUs hold for fscontext are added to
vnode's `ext`; fscontext's view of the count is the count less
everything vnode accounts for, which is what `fside` computes. The
joined invariant (`Inv`) is the two invariants of the two views.

A step of the joined program by a CPU inside vnode's round is then a
step of vnode's program on vnode's view (the instruction is the same
one, moved; `vAligned`), and leaves fscontext's view as it was; and
the same the other way. Three things are not that simple and are
argued here: the instructions that read or write the word a view
changes (vnode's three on `ext`, fscontext's on the count), where the
values read differ between the view and the joined state and the
modules' invariants are shown not to care (files/vnode_gauge.lean,
files/fscontext_gauge.lean: `Eqv`, `regauge`); the test's "make a
vnode" on the contexts' side finding a count its own view calls zero
(`Fsc.Inv.make_refused`); and a CPU passing from one round to the
other, where its hand changes sides (`park`).

`vnode_count` is the theorem: in every reachable state a vnode's
count is the filesystems' own references (`ext`: what vnode.lean's
test keeps elsewhere, now with the contexts taken out of it), the
contexts' root and current-directory words naming it, the open files'
words, the mounts' root and covered words, and the references the
CPUs hold, in a walk's hand or between a count and a word, as the two
modules list them by pc; `freed_unnamed`, at zero none of those is
left; `named_live`, a vnode any of the four kinds of word names is not
released. No assumption about the other module is left in either
half: what vnode.lean took of the callers of `ext` and fscontext.lean
of the callers that hand it a vnode is here the other's code.

What is assumed beyond the model is what the two modules assume (the
adaptive lock by its specification here; files/vcount_inv.lean has the
program with the lock's real bodies and vnode.c's own vnode_put). The
proof is under SC.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Vc
open Model Files.Join Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

/-! ## The program -/

/-- The round a test program runs forever: its loop's body. -/
def bodyOf : Stmt → Stmt
  | .«while» _ b => b
  | .seq _ (.«while» _ b) => b
  | _ => .skip

/-- What every CPU in the proof runs, forever: a round of
files/vnode.lean's test or a round of files/fscontext.lean's. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.«while» .tt (.seq (.assign "f" (.lit 0)) (.seq (.choose "side" (.lit 2))
     (.ite (.eq (.var "side") (.lit 0)) (bodyOf Vn.test) (bodyOf (Fsc.test acq rel))))))

/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
/-- The program as a literal: pcs 6 to 602 are vnode.lean's 1 to 597,
pcs 603 to 801 fscontext.lean's 3 to 201. -/
def progL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 803,   -- 2
      .assign "f" (.lit 0),   -- 3
      .choose "side" (.lit 2),   -- 4
      .br (.eq (.var "side") (.lit 0)) 603,   -- 5
      .choose "op" (.lit 15),   -- 6
      .br (.eq (.var "op") (.lit 0)) 17,   -- 7
      .br (.eq (.var "hv") (.lit 0)) 16,   -- 8
      .choose "mv" (.lit 3),   -- 9
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 10
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 11
      .br (.eq (.var "ok") (.lit 0)) 15,   -- 12
      .assign "hv" (.var "mv"),   -- 13
      .jmp 15,   -- 14
      .jmp 16,   -- 15
      .jmp 602,   -- 16
      .br (.eq (.var "op") (.lit 1)) 24,   -- 17
      .br (.ne (.var "hv") (.lit 0)) 23,   -- 18
      .assign "v" (.var "hv"),   -- 19
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 20
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 21
      .jmp 23,   -- 22
      .jmp 602,   -- 23
      .br (.eq (.var "op") (.lit 2)) 37,   -- 24
      .br (.eq (.var "hv") (.lit 0)) 36,   -- 25
      .choose "mv" (.lit 3),   -- 26
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 27
      .load "e" (Ref.at "ext" (.var "mv")),   -- 28
      .br (.ne (.var "e") (.lit 0)) 35,   -- 29
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 30
      .br (.eq (.var "ok") (.var "e")) 34,   -- 31
      .assign "hv" (.var "mv"),   -- 32
      .jmp 34,   -- 33
      .jmp 35,   -- 34
      .jmp 36,   -- 35
      .jmp 602,   -- 36
      .br (.eq (.var "op") (.lit 3)) 52,   -- 37
      .br (.ne (.var "hv") (.lit 0)) 51,   -- 38
      .assign "v" (.var "hv"),   -- 39
      .assign "hv" (.lit 0),   -- 40
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 41
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 42
      .br (.ne (.var "sn") (.var "ov")) 47,   -- 43
      .assign "ov" (.var "sn"),   -- 44
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 45
      .jmp 43,   -- 46
      .br (.eq (.var "ov") (.lit 1)) 50,   -- 47
      .prim "vnode_release(v)",   -- 48
      .jmp 50,   -- 49
      .jmp 51,   -- 50
      .jmp 602,   -- 51
      .br (.eq (.var "op") (.lit 4)) 100,   -- 52
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 99,   -- 53
      .assign "v" (.var "hv"),   -- 54
      .choose "nf" (.lit 4),   -- 55
      .br (.ne (.var "nf") (.lit 0)) 63,   -- 56
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 57
      .br (.eq (.var "ok") (.lit 0)) 61,   -- 58
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 59
      .jmp 62,   -- 60
      .assign "nf" (.lit 0),   -- 61
      .jmp 63,   -- 62
      .br (.eq (.var "nf") (.sym "NULL" 0)) 66,   -- 63
      .jmp 95,   -- 64
      .jmp 66,   -- 65
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 66
      .xchg "_" (Ref.at "fv" (.var "nf")) (.var "v"),   -- 67
      .choose "r" (.lit 2),   -- 68
      .br (.ne (.var "r") (.lit 0)) 95,   -- 69
      .load "ov" (Ref.at "frefs" (.var "nf")),   -- 70
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 71
      .br (.ne (.var "sn") (.var "ov")) 76,   -- 72
      .assign "ov" (.var "sn"),   -- 73
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 74
      .jmp 72,   -- 75
      .br (.ne (.var "ov") (.lit 1)) 79,   -- 76
      .jmp 93,   -- 77
      .jmp 79,   -- 78
      .prim "file_release(nf)",   -- 79
      .xchg "x" (Ref.at "fv" (.var "nf")) (.sym "NULL" 0),   -- 80
      .br (.ne (.var "x") (.sym "NULL" 0)) 92,   -- 81
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 82
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 83
      .br (.ne (.var "sn") (.var "ov")) 88,   -- 84
      .assign "ov" (.var "sn"),   -- 85
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 86
      .jmp 84,   -- 87
      .br (.eq (.var "ov") (.lit 1)) 91,   -- 88
      .prim "vnode_release(x)",   -- 89
      .jmp 91,   -- 90
      .jmp 92,   -- 91
      .xchg "_" (Ref.at "flive" (.var "nf")) (.lit 0),   -- 92
      .jmp 95,   -- 93
      .jmp 95,   -- 94
      .br (.and (.ne (.var "nf") (.lit 0)) (.eq (.var "r") (.lit 0))) 98,   -- 95
      .assign "hf" (.var "nf"),   -- 96
      .jmp 98,   -- 97
      .jmp 99,   -- 98
      .jmp 602,   -- 99
      .br (.eq (.var "op") (.lit 5)) 113,   -- 100
      .br (.eq (.var "hf") (.lit 0)) 112,   -- 101
      .choose "nf" (.lit 4),   -- 102
      .br (.ne (.var "nf") (.lit 0)) 110,   -- 103
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 104
      .br (.eq (.var "ok") (.lit 0)) 108,   -- 105
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 106
      .jmp 109,   -- 107
      .assign "nf" (.lit 0),   -- 108
      .jmp 110,   -- 109
      .assign "hf" (.var "nf"),   -- 110
      .jmp 112,   -- 111
      .jmp 602,   -- 112
      .br (.eq (.var "op") (.lit 6)) 120,   -- 113
      .br (.ne (.var "hf") (.lit 0)) 119,   -- 114
      .assign "f" (.var "hf"),   -- 115
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 116
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 117
      .jmp 119,   -- 118
      .jmp 602,   -- 119
      .br (.eq (.var "op") (.lit 7)) 133,   -- 120
      .br (.eq (.var "hf") (.lit 0)) 132,   -- 121
      .choose "mf" (.lit 3),   -- 122
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 123
      .load "e" (Ref.at "fext" (.var "mf")),   -- 124
      .br (.ne (.var "e") (.lit 0)) 131,   -- 125
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 126
      .br (.eq (.var "ok") (.var "e")) 130,   -- 127
      .assign "hf" (.var "mf"),   -- 128
      .jmp 130,   -- 129
      .jmp 131,   -- 130
      .jmp 132,   -- 131
      .jmp 602,   -- 132
      .br (.eq (.var "op") (.lit 8)) 162,   -- 133
      .br (.ne (.var "hf") (.lit 0)) 161,   -- 134
      .assign "f" (.var "hf"),   -- 135
      .assign "hf" (.lit 0),   -- 136
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 137
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 138
      .br (.ne (.var "sn") (.var "ov")) 143,   -- 139
      .assign "ov" (.var "sn"),   -- 140
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 141
      .jmp 139,   -- 142
      .br (.ne (.var "ov") (.lit 1)) 146,   -- 143
      .jmp 160,   -- 144
      .jmp 146,   -- 145
      .prim "file_release(f)",   -- 146
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 147
      .br (.ne (.var "x") (.sym "NULL" 0)) 159,   -- 148
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 149
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 150
      .br (.ne (.var "sn") (.var "ov")) 155,   -- 151
      .assign "ov" (.var "sn"),   -- 152
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 153
      .jmp 151,   -- 154
      .br (.eq (.var "ov") (.lit 1)) 158,   -- 155
      .prim "vnode_release(x)",   -- 156
      .jmp 158,   -- 157
      .jmp 159,   -- 158
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 159
      .jmp 161,   -- 160
      .jmp 602,   -- 161
      .br (.eq (.var "op") (.lit 9)) 172,   -- 162
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 171,   -- 163
      .assign "f" (.var "hf"),   -- 164
      .load "x" (Ref.at "fv" (.var "f")),   -- 165
      .br (.ne (.var "x") (.sym "NULL" 0)) 169,   -- 166
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 167
      .jmp 169,   -- 168
      .assign "hv" (.var "x"),   -- 169
      .jmp 171,   -- 170
      .jmp 602,   -- 171
      .br (.eq (.var "op") (.lit 10)) 217,   -- 172
      .assign "at" (.var "hv"),   -- 173
      .choose "nm" (.lit 3),   -- 174
      .br (.ne (.var "nm") (.lit 0)) 181,   -- 175
      .cas "ok" (Ref.at "mlive" (.var "nm")) (.lit 0) (.lit 1),   -- 176
      .br (.ne (.var "ok") (.lit 0)) 180,   -- 177
      .assign "nm" (.lit 0),   -- 178
      .jmp 180,   -- 179
      .jmp 181,   -- 180
      .br (.eq (.var "nm") (.sym "NULL" 0)) 184,   -- 181
      .jmp 216,   -- 182
      .jmp 184,   -- 183
      .br (.ne (.var "at") (.sym "NULL" 0)) 187,   -- 184
      .fetchAdd "_" (Ref.at "vcnt" (.var "at")) (.lit 1),   -- 185
      .jmp 187,   -- 186
      .choose "root" (.lit 4),   -- 187
      .br (.ne (.var "root") (.lit 0)) 194,   -- 188
      .cas "ok" (Ref.at "vcnt" (.var "root")) (.lit 0) (.lit 1),   -- 189
      .br (.ne (.var "ok") (.lit 0)) 193,   -- 190
      .assign "root" (.lit 0),   -- 191
      .jmp 193,   -- 192
      .jmp 194,   -- 193
      .br (.eq (.var "root") (.lit 0)) 197,   -- 194
      .assign "r" (.lit 1),   -- 195
      .jmp 198,   -- 196
      .assign "r" (.lit 0),   -- 197
      .br (.ne (.var "r") (.lit 0)) 214,   -- 198
      .br (.ne (.var "at") (.sym "NULL" 0)) 210,   -- 199
      .load "ov" (Ref.at "vcnt" (.var "at")),   -- 200
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 201
      .br (.ne (.var "sn") (.var "ov")) 206,   -- 202
      .assign "ov" (.var "sn"),   -- 203
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 204
      .jmp 202,   -- 205
      .br (.eq (.var "ov") (.lit 1)) 209,   -- 206
      .prim "vnode_release(at)",   -- 207
      .jmp 209,   -- 208
      .jmp 210,   -- 209
      .xchg "_" (Ref.at "mlive" (.var "nm")) (.lit 0),   -- 210
      .assign "nm" (.sym "NULL" 0),   -- 211
      .jmp 216,   -- 212
      .jmp 214,   -- 213
      .xchg "_" (Ref.at "mcov" (.var "nm")) (.var "at"),   -- 214
      .xchg "_" (Ref.at "mroot" (.var "nm")) (.var "root"),   -- 215
      .jmp 602,   -- 216
      .br (.eq (.var "op") (.lit 11)) 227,   -- 217
      .br (.eq (.var "hv") (.lit 0)) 226,   -- 218
      .choose "m" (.lit 3),   -- 219
      .load "x" (Ref.at "mroot" (.var "m")),   -- 220
      .br (.ne (.var "x") (.sym "NULL" 0)) 224,   -- 221
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 222
      .jmp 224,   -- 223
      .assign "hv" (.var "x"),   -- 224
      .jmp 226,   -- 225
      .jmp 602,   -- 226
      .br (.eq (.var "op") (.lit 12)) 237,   -- 227
      .br (.eq (.var "hv") (.lit 0)) 236,   -- 228
      .choose "m" (.lit 3),   -- 229
      .load "x" (Ref.at "mcov" (.var "m")),   -- 230
      .br (.ne (.var "x") (.sym "NULL" 0)) 234,   -- 231
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 232
      .jmp 234,   -- 233
      .assign "hv" (.var "x"),   -- 234
      .jmp 236,   -- 235
      .jmp 602,   -- 236
      .br (.eq (.var "op") (.lit 13)) 446,   -- 237
      .assign "ls" (.var "hv"),   -- 238
      .choose "lk" (.lit 2),   -- 239
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 255,   -- 240
      .choose "root" (.lit 4),   -- 241
      .br (.ne (.var "root") (.lit 0)) 245,   -- 242
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 243
      .jmp 245,   -- 244
      .br (.ne (.var "root") (.sym "NULL" 0)) 254,   -- 245
      .br (.ne (.var "ls") (.sym "NULL" 0)) 250,   -- 246
      .assign "start" (.var "ls"),   -- 247
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 248
      .jmp 253,   -- 249
      .choose "start" (.lit 3),   -- 250
      .assign "start" (.add (.var "start") (.lit 1)),   -- 251
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 252
      .jmp 254,   -- 253
      .jmp 265,   -- 254
      .choose "m" (.lit 3),   -- 255
      .load "x" (Ref.at "mroot" (.var "m")),   -- 256
      .br (.ne (.var "x") (.sym "NULL" 0)) 260,   -- 257
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 258
      .jmp 260,   -- 259
      .assign "root" (.var "x"),   -- 260
      .br (.ne (.var "root") (.sym "NULL" 0)) 265,   -- 261
      .assign "start" (.var "root"),   -- 262
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 263
      .jmp 265,   -- 264
      .br (.ne (.var "root") (.sym "NULL" 0)) 428,   -- 265
      .assign "cur" (.var "start"),   -- 266
      .choose "wk" (.lit 2),   -- 267
      .br (.ne (.var "wk") (.lit 0)) 281,   -- 268
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 269
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 270
      .br (.ne (.var "sn") (.var "ov")) 275,   -- 271
      .assign "ov" (.var "sn"),   -- 272
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 273
      .jmp 271,   -- 274
      .br (.eq (.var "ov") (.lit 1)) 278,   -- 275
      .prim "vnode_release(cur)",   -- 276
      .jmp 278,   -- 277
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 278
      .assign "cur" (.var "root"),   -- 279
      .jmp 281,   -- 280
      .br .tt 418,   -- 281
      .choose "wk" (.lit 5),   -- 282
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 288,   -- 283
      .assign "w" (.var "cur"),   -- 284
      .assign "r" (.lit 0),   -- 285
      .jmp 418,   -- 286
      .jmp 288,   -- 287
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 301,   -- 288
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 289
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 290
      .br (.ne (.var "sn") (.var "ov")) 295,   -- 291
      .assign "ov" (.var "sn"),   -- 292
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 293
      .jmp 291,   -- 294
      .br (.eq (.var "ov") (.lit 1)) 298,   -- 295
      .prim "vnode_release(cur)",   -- 296
      .jmp 298,   -- 297
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 298
      .jmp 418,   -- 299
      .jmp 301,   -- 300
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 314,   -- 301
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 302
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 303
      .br (.ne (.var "sn") (.var "ov")) 308,   -- 304
      .assign "ov" (.var "sn"),   -- 305
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 306
      .jmp 304,   -- 307
      .br (.eq (.var "ov") (.lit 1)) 311,   -- 308
      .prim "vnode_release(cur)",   -- 309
      .jmp 311,   -- 310
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 311
      .jmp 418,   -- 312
      .jmp 314,   -- 313
      .assign "dir" (.var "cur"),   -- 314
      .choose "sk" (.lit 4),   -- 315
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 329,   -- 316
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 317
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 318
      .br (.ne (.var "sn") (.var "ov")) 323,   -- 319
      .assign "ov" (.var "sn"),   -- 320
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 321
      .jmp 319,   -- 322
      .br (.eq (.var "ov") (.lit 1)) 326,   -- 323
      .prim "vnode_release(dir)",   -- 324
      .jmp 326,   -- 325
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 326
      .jmp 396,   -- 327
      .jmp 329,   -- 328
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 334,   -- 329
      .assign "w" (.var "dir"),   -- 330
      .assign "r" (.lit 0),   -- 331
      .jmp 396,   -- 332
      .jmp 334,   -- 333
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 358,   -- 334
      .choose "m" (.lit 3),   -- 335
      .br (.ne (.var "m") (.sym "NULL" 0)) 357,   -- 336
      .load "x" (Ref.at "mcov" (.var "m")),   -- 337
      .br (.ne (.var "x") (.sym "NULL" 0)) 341,   -- 338
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 339
      .jmp 341,   -- 340
      .assign "c" (.var "x"),   -- 341
      .br (.ne (.var "c") (.sym "NULL" 0)) 355,   -- 342
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 343
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 344
      .br (.ne (.var "sn") (.var "ov")) 349,   -- 345
      .assign "ov" (.var "sn"),   -- 346
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 347
      .jmp 345,   -- 348
      .br (.eq (.var "ov") (.lit 1)) 352,   -- 349
      .prim "vnode_release(dir)",   -- 350
      .jmp 352,   -- 351
      .assign "dir" (.var "c"),   -- 352
      .choose "m" (.lit 3),   -- 353
      .jmp 356,   -- 354
      .assign "m" (.sym "NULL" 0),   -- 355
      .jmp 336,   -- 356
      .jmp 358,   -- 357
      .choose "w" (.lit 4),   -- 358
      .br (.ne (.var "w") (.lit 0)) 363,   -- 359
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 360
      .assign "r" (.lit 0),   -- 361
      .jmp 364,   -- 362
      .assign "r" (.lit 1),   -- 363
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 364
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 365
      .br (.ne (.var "sn") (.var "ov")) 370,   -- 366
      .assign "ov" (.var "sn"),   -- 367
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 368
      .jmp 366,   -- 369
      .br (.eq (.var "ov") (.lit 1)) 373,   -- 370
      .prim "vnode_release(dir)",   -- 371
      .jmp 373,   -- 372
      .br (.ne (.var "r") (.lit 0)) 376,   -- 373
      .jmp 396,   -- 374
      .jmp 376,   -- 375
      .choose "m" (.lit 3),   -- 376
      .br (.ne (.var "m") (.sym "NULL" 0)) 396,   -- 377
      .load "x" (Ref.at "mroot" (.var "m")),   -- 378
      .br (.ne (.var "x") (.sym "NULL" 0)) 382,   -- 379
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 380
      .jmp 382,   -- 381
      .assign "c" (.var "x"),   -- 382
      .br (.ne (.var "c") (.sym "NULL" 0)) 395,   -- 383
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 384
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 385
      .br (.ne (.var "sn") (.var "ov")) 390,   -- 386
      .assign "ov" (.var "sn"),   -- 387
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 388
      .jmp 386,   -- 389
      .br (.eq (.var "ov") (.lit 1)) 393,   -- 390
      .prim "vnode_release(w)",   -- 391
      .jmp 393,   -- 392
      .assign "w" (.var "c"),   -- 393
      .jmp 395,   -- 394
      .jmp 396,   -- 395
      .br (.ne (.var "r") (.lit 0)) 399,   -- 396
      .jmp 418,   -- 397
      .jmp 399,   -- 398
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 416,   -- 399
      .choose "nd" (.lit 2),   -- 400
      .br (.ne (.var "nd") (.lit 0)) 414,   -- 401
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 402
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 403
      .br (.ne (.var "sn") (.var "ov")) 408,   -- 404
      .assign "ov" (.var "sn"),   -- 405
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 406
      .jmp 404,   -- 407
      .br (.eq (.var "ov") (.lit 1)) 411,   -- 408
      .prim "vnode_release(w)",   -- 409
      .jmp 411,   -- 410
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 411
      .jmp 418,   -- 412
      .jmp 415,   -- 413
      .jmp 418,   -- 414
      .jmp 416,   -- 415
      .assign "cur" (.var "w"),   -- 416
      .jmp 281,   -- 417
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 418
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 419
      .br (.ne (.var "sn") (.var "ov")) 424,   -- 420
      .assign "ov" (.var "sn"),   -- 421
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 422
      .jmp 420,   -- 423
      .br (.eq (.var "ov") (.lit 1)) 427,   -- 424
      .prim "vnode_release(root)",   -- 425
      .jmp 427,   -- 426
      .jmp 429,   -- 427
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 428
      .br (.ne (.var "ls") (.sym "NULL" 0)) 442,   -- 429
      .assign "v" (.var "hv"),   -- 430
      .assign "hv" (.lit 0),   -- 431
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 432
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 433
      .br (.ne (.var "sn") (.var "ov")) 438,   -- 434
      .assign "ov" (.var "sn"),   -- 435
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 436
      .jmp 434,   -- 437
      .br (.eq (.var "ov") (.lit 1)) 441,   -- 438
      .prim "vnode_release(v)",   -- 439
      .jmp 441,   -- 440
      .jmp 442,   -- 441
      .br (.eq (.var "r") (.lit 0)) 445,   -- 442
      .assign "hv" (.var "w"),   -- 443
      .jmp 445,   -- 444
      .jmp 602,   -- 445
      .br (.ne (.var "hv") (.lit 0)) 602,   -- 446
      .assign "v" (.var "hv"),   -- 447
      .choose "root" (.lit 4),   -- 448
      .br (.ne (.var "root") (.lit 0)) 452,   -- 449
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 450
      .jmp 452,   -- 451
      .br (.ne (.var "root") (.sym "NULL" 0)) 600,   -- 452
      .assign "cur" (.var "v"),   -- 453
      .fetchAdd "_" (Ref.at "vcnt" (.var "cur")) (.lit 1),   -- 454
      .assign "r" (.lit 0),   -- 455
      .br (.ne (.var "cur") (.var "root")) 581,   -- 456
      .assign "dir" (.var "cur"),   -- 457
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 458
      .choose "sk" (.lit 4),   -- 459
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 473,   -- 460
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 461
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 462
      .br (.ne (.var "sn") (.var "ov")) 467,   -- 463
      .assign "ov" (.var "sn"),   -- 464
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 465
      .jmp 463,   -- 466
      .br (.eq (.var "ov") (.lit 1)) 470,   -- 467
      .prim "vnode_release(dir)",   -- 468
      .jmp 470,   -- 469
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 470
      .jmp 540,   -- 471
      .jmp 473,   -- 472
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 478,   -- 473
      .assign "w" (.var "dir"),   -- 474
      .assign "r" (.lit 0),   -- 475
      .jmp 540,   -- 476
      .jmp 478,   -- 477
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 502,   -- 478
      .choose "m" (.lit 3),   -- 479
      .br (.ne (.var "m") (.sym "NULL" 0)) 501,   -- 480
      .load "x" (Ref.at "mcov" (.var "m")),   -- 481
      .br (.ne (.var "x") (.sym "NULL" 0)) 485,   -- 482
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 483
      .jmp 485,   -- 484
      .assign "c" (.var "x"),   -- 485
      .br (.ne (.var "c") (.sym "NULL" 0)) 499,   -- 486
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 487
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 488
      .br (.ne (.var "sn") (.var "ov")) 493,   -- 489
      .assign "ov" (.var "sn"),   -- 490
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 491
      .jmp 489,   -- 492
      .br (.eq (.var "ov") (.lit 1)) 496,   -- 493
      .prim "vnode_release(dir)",   -- 494
      .jmp 496,   -- 495
      .assign "dir" (.var "c"),   -- 496
      .choose "m" (.lit 3),   -- 497
      .jmp 500,   -- 498
      .assign "m" (.sym "NULL" 0),   -- 499
      .jmp 480,   -- 500
      .jmp 502,   -- 501
      .choose "w" (.lit 4),   -- 502
      .br (.ne (.var "w") (.lit 0)) 507,   -- 503
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 504
      .assign "r" (.lit 0),   -- 505
      .jmp 508,   -- 506
      .assign "r" (.lit 1),   -- 507
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 508
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 509
      .br (.ne (.var "sn") (.var "ov")) 514,   -- 510
      .assign "ov" (.var "sn"),   -- 511
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 512
      .jmp 510,   -- 513
      .br (.eq (.var "ov") (.lit 1)) 517,   -- 514
      .prim "vnode_release(dir)",   -- 515
      .jmp 517,   -- 516
      .br (.ne (.var "r") (.lit 0)) 520,   -- 517
      .jmp 540,   -- 518
      .jmp 520,   -- 519
      .choose "m" (.lit 3),   -- 520
      .br (.ne (.var "m") (.sym "NULL" 0)) 540,   -- 521
      .load "x" (Ref.at "mroot" (.var "m")),   -- 522
      .br (.ne (.var "x") (.sym "NULL" 0)) 526,   -- 523
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 524
      .jmp 526,   -- 525
      .assign "c" (.var "x"),   -- 526
      .br (.ne (.var "c") (.sym "NULL" 0)) 539,   -- 527
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 528
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 529
      .br (.ne (.var "sn") (.var "ov")) 534,   -- 530
      .assign "ov" (.var "sn"),   -- 531
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 532
      .jmp 530,   -- 533
      .br (.eq (.var "ov") (.lit 1)) 537,   -- 534
      .prim "vnode_release(w)",   -- 535
      .jmp 537,   -- 536
      .assign "w" (.var "c"),   -- 537
      .jmp 539,   -- 538
      .jmp 540,   -- 539
      .br (.ne (.var "r") (.lit 0)) 543,   -- 540
      .jmp 581,   -- 541
      .jmp 543,   -- 542
      .choose "r" (.lit 2),   -- 543
      .br (.ne (.var "r") (.lit 0)) 556,   -- 544
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 545
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 546
      .br (.ne (.var "sn") (.var "ov")) 551,   -- 547
      .assign "ov" (.var "sn"),   -- 548
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 549
      .jmp 547,   -- 550
      .br (.eq (.var "ov") (.lit 1)) 554,   -- 551
      .prim "vnode_release(w)",   -- 552
      .jmp 554,   -- 553
      .jmp 581,   -- 554
      .jmp 556,   -- 555
      .choose "nd" (.lit 2),   -- 556
      .br (.ne (.var "nd") (.lit 0)) 570,   -- 557
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 558
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 559
      .br (.ne (.var "sn") (.var "ov")) 564,   -- 560
      .assign "ov" (.var "sn"),   -- 561
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 562
      .jmp 560,   -- 563
      .br (.eq (.var "ov") (.lit 1)) 567,   -- 564
      .prim "vnode_release(w)",   -- 565
      .jmp 567,   -- 566
      .assign "r" (.sym "ERR(ERANGE)" 1),   -- 567
      .jmp 581,   -- 568
      .jmp 570,   -- 569
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 570
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 571
      .br (.ne (.var "sn") (.var "ov")) 576,   -- 572
      .assign "ov" (.var "sn"),   -- 573
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 574
      .jmp 572,   -- 575
      .br (.eq (.var "ov") (.lit 1)) 579,   -- 576
      .prim "vnode_release(cur)",   -- 577
      .jmp 579,   -- 578
      .assign "cur" (.var "w"),   -- 579
      .jmp 456,   -- 580
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 581
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 582
      .br (.ne (.var "sn") (.var "ov")) 587,   -- 583
      .assign "ov" (.var "sn"),   -- 584
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 585
      .jmp 583,   -- 586
      .br (.eq (.var "ov") (.lit 1)) 590,   -- 587
      .prim "vnode_release(cur)",   -- 588
      .jmp 590,   -- 589
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 590
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 591
      .br (.ne (.var "sn") (.var "ov")) 596,   -- 592
      .assign "ov" (.var "sn"),   -- 593
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 594
      .jmp 592,   -- 595
      .br (.eq (.var "ov") (.lit 1)) 599,   -- 596
      .prim "vnode_release(root)",   -- 597
      .jmp 599,   -- 598
      .jmp 601,   -- 599
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 600
      .jmp 602,   -- 601
      .jmp 802,   -- 602
      .choose "op" (.lit 10),   -- 603
      .br (.eq (.var "op") (.lit 0)) 626,   -- 604
      .br (.and (.eq (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 625,   -- 605
      .assign "root" (.var "hv"),   -- 606
      .choose "nt" (.lit 4),   -- 607
      .br (.ne (.var "nt") (.lit 0)) 615,   -- 608
      .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 609
      .br (.eq (.var "ok") (.lit 0)) 613,   -- 610
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 611
      .jmp 614,   -- 612
      .assign "nt" (.lit 0),   -- 613
      .jmp 615,   -- 614
      .br (.eq (.var "nt") (.sym "NULL" 0)) 618,   -- 615
      .jmp 623,   -- 616
      .jmp 618,   -- 617
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 618
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "root"),   -- 619
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 620
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "root"),   -- 621
      .store (Ref.at "umask" (.var "nt")) (.sym "022" 18),   -- 622
      .assign "tab" (.var "nt"),   -- 623
      .jmp 625,   -- 624
      .jmp 762,   -- 625
      .br (.eq (.var "op") (.lit 1)) 666,   -- 626
      .br (.ne (.var "tab") (.lit 0)) 665,   -- 627
      .assign "src" (.var "tab"),   -- 628
      .choose "nt" (.lit 4),   -- 629
      .br (.ne (.var "nt") (.lit 0)) 637,   -- 630
      .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 631
      .br (.eq (.var "ok") (.lit 0)) 635,   -- 632
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 633
      .jmp 636,   -- 634
      .assign "nt" (.lit 0),   -- 635
      .jmp 637,   -- 636
      .br (.eq (.var "nt") (.sym "NULL" 0)) 640,   -- 637
      .jmp 658,   -- 638
      .jmp 640,   -- 639
      .assign "l" (.var "src"),   -- 640
      .assign "me" .cpu,   -- 641
      .load "self" (Ref.at "current" (.var "me")),   -- 642
      .br .tt 649,   -- 643
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 644
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 648,   -- 645
      .jmp 649,   -- 646
      .jmp 648,   -- 647
      .jmp 643,   -- 648
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 0))),   -- 649
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 650
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "f"),   -- 651
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 1))),   -- 652
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 653
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "f"),   -- 654
      .load "e" (Ref.at "umask" (.var "src")),   -- 655
      .store (Ref.at "umask" (.var "nt")) (.var "e"),   -- 656
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 657
      .br (.ne (.var "nt") (.lit 0)) 664,   -- 658
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 659
      .br (.ne (.var "bx") (.lit 0)) 663,   -- 660
      .assign "pt" (.var "nt"),   -- 661
      .jmp 663,   -- 662
      .jmp 664,   -- 663
      .jmp 665,   -- 664
      .jmp 762,   -- 665
      .br (.eq (.var "op") (.lit 2)) 676,   -- 666
      .br (.ne (.var "tab") (.lit 0)) 675,   -- 667
      .assign "fc" (.var "tab"),   -- 668
      .fetchAdd "_" (Ref.at "refs" (.var "fc")) (.lit 1),   -- 669
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 670
      .br (.ne (.var "bx") (.lit 0)) 674,   -- 671
      .assign "pt" (.var "tab"),   -- 672
      .jmp 674,   -- 673
      .jmp 675,   -- 674
      .jmp 762,   -- 675
      .br (.eq (.var "op") (.lit 3)) 681,   -- 676
      .br (.eq (.var "tab") (.lit 0)) 680,   -- 677
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 678
      .jmp 680,   -- 679
      .jmp 762,   -- 680
      .br (.eq (.var "op") (.lit 4)) 687,   -- 681
      .br (.ne (.var "tab") (.lit 0)) 686,   -- 682
      .assign "pt" (.var "tab"),   -- 683
      .assign "tab" (.lit 0),   -- 684
      .jmp 686,   -- 685
      .jmp 762,   -- 686
      .br (.eq (.var "op") (.lit 5)) 697,   -- 687
      .br (.eq (.var "hv") (.lit 0)) 696,   -- 688
      .choose "mv" (.lit 3),   -- 689
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 690
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 691
      .br (.eq (.var "ok") (.lit 0)) 695,   -- 692
      .assign "hv" (.var "mv"),   -- 693
      .jmp 695,   -- 694
      .jmp 696,   -- 695
      .jmp 762,   -- 696
      .br (.eq (.var "op") (.lit 6)) 715,   -- 697
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 714,   -- 698
      .assign "fc" (.var "tab"),   -- 699
      .assign "l" (.var "fc"),   -- 700
      .assign "me" .cpu,   -- 701
      .load "self" (Ref.at "current" (.var "me")),   -- 702
      .br .tt 709,   -- 703
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 704
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 708,   -- 705
      .jmp 709,   -- 706
      .jmp 708,   -- 707
      .jmp 703,   -- 708
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 709
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 710
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 711
      .assign "hv" (.var "f"),   -- 712
      .jmp 714,   -- 713
      .jmp 762,   -- 714
      .br (.eq (.var "op") (.lit 7)) 733,   -- 715
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 732,   -- 716
      .assign "fc" (.var "tab"),   -- 717
      .assign "l" (.var "fc"),   -- 718
      .assign "me" .cpu,   -- 719
      .load "self" (Ref.at "current" (.var "me")),   -- 720
      .br .tt 727,   -- 721
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 722
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 726,   -- 723
      .jmp 727,   -- 724
      .jmp 726,   -- 725
      .jmp 721,   -- 726
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 727
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 728
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 729
      .assign "hv" (.var "f"),   -- 730
      .jmp 732,   -- 731
      .jmp 762,   -- 732
      .br (.eq (.var "op") (.lit 8)) 758,   -- 733
      .br (.and (.ne (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 757,   -- 734
      .assign "fc" (.var "tab"),   -- 735
      .assign "nv" (.var "hv"),   -- 736
      .assign "l" (.var "fc"),   -- 737
      .assign "me" .cpu,   -- 738
      .load "self" (Ref.at "current" (.var "me")),   -- 739
      .br .tt 746,   -- 740
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 741
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 745,   -- 742
      .jmp 746,   -- 743
      .jmp 745,   -- 744
      .jmp 740,   -- 745
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 746
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.var "nv"),   -- 747
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 748
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 749
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 750
      .br (.ne (.var "sn") (.var "ov")) 755,   -- 751
      .assign "ov" (.var "sn"),   -- 752
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 753
      .jmp 751,   -- 754
      .assign "hv" (.lit 0),   -- 755
      .jmp 757,   -- 756
      .jmp 762,   -- 757
      .br (.ne (.var "hv") (.lit 0)) 762,   -- 758
      .assign "pv" (.var "hv"),   -- 759
      .assign "hv" (.lit 0),   -- 760
      .jmp 762,   -- 761
      .br (.ne (.var "pt") (.lit 0)) 792,   -- 762
      .assign "fc" (.var "pt"),   -- 763
      .load "ov" (Ref.at "refs" (.var "fc")),   -- 764
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 765
      .br (.ne (.var "sn") (.var "ov")) 770,   -- 766
      .assign "ov" (.var "sn"),   -- 767
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 768
      .jmp 766,   -- 769
      .br (.ne (.var "ov") (.lit 1)) 773,   -- 770
      .jmp 790,   -- 771
      .jmp 773,   -- 772
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 773
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))) (.sym "NULL" 0),   -- 774
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 775
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 776
      .br (.ne (.var "sn") (.var "ov")) 781,   -- 777
      .assign "ov" (.var "sn"),   -- 778
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 779
      .jmp 777,   -- 780
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 781
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.sym "NULL" 0),   -- 782
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 783
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 784
      .br (.ne (.var "sn") (.var "ov")) 789,   -- 785
      .assign "ov" (.var "sn"),   -- 786
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 787
      .jmp 785,   -- 788
      .xchg "_" (Ref.at "clive" (.var "fc")) (.lit 0),   -- 789
      .assign "pt" (.lit 0),   -- 790
      .jmp 792,   -- 791
      .br (.ne (.var "pv") (.lit 0)) 802,   -- 792
      .assign "f" (.var "pv"),   -- 793
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 794
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 795
      .br (.ne (.var "sn") (.var "ov")) 800,   -- 796
      .assign "ov" (.var "sn"),   -- 797
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 798
      .jmp 796,   -- 799
      .assign "pv" (.lit 0),   -- 800
      .jmp 802,   -- 801
      .jmp 2   -- 802
    ]

set_option maxRecDepth 32000 in
theorem progA_eq : progA = progL := by
  decide

/-! ## The two programs inside it

Every instruction of vnode.lean's round is in the joined program five
higher, and every one of fscontext.lean's four hundred and five
higher (its first two, the CPU's start, where they were); and each is
of a kind the proof has a case for (`vOK`, `fOK`). -/

/-- The words fscontext.lean's invariant reads, and vnode.lean's. -/
def ctxW (w : String) : Bool :=
  w == "current" || w == "owner" || w == "slot" || w == "refs" || w == "clive" || w == "box"
def vnW (w : String) : Bool :=
  w == "flive" || w == "frefs" || w == "fv" || w == "fext" || w == "mlive" || w == "mcov" || w == "mroot"

/-- vnode.lean's three instructions on `ext`. -/
def extAdd : Instr := .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1)
def extLoad : Instr := .load "e" (Ref.at "ext" (.var "mv"))
def extCas : Instr := .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1))

/-- An instruction of vnode's round at its pc `q`: it touches no word
of the contexts and not the count's view, assigns no local a parked
CPU keeps for the contexts, stays inside the round, and reads or
writes `ext` only as one of the three. -/
def vOK (q : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (match wordOf ins with | some w => !ctxW w | none => true) &&
  (match localOf ins with
   | some x => !(x == "tab" || x == "pt" || x == "pv" || x == "nt" || x == "fc" || x == "src")
   | none => true) &&
  (ins.succs q).all (fun t => decide (1 ≤ t) && decide (t ≤ 597)) &&
  (wordOf ins != some "ext" || (q == 16 && ins == extAdd) || (q == 23 && ins == extLoad) ||
    (q == 25 && ins == extCas))

/-- fscontext.lean's instructions on a vnode's count: a vnode_get, a
vnode_put's load and its exchange, the test's make. -/
def cntGet (x : String) : Instr := .fetchAdd "_" (Ref.at "vcnt" (.var x)) (.lit 1)
def cntLoad : Instr := .load "ov" (Ref.at "vcnt" (.var "f"))
def cntCas : Instr := .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1))
def cntMake : Instr := .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1)

/-- An instruction of fscontext's round at its pc `q`: it touches no
word of vnode's and not `ext`, assigns no local a parked CPU keeps for
vnode, stays inside the round or ends it, and reads or writes a
vnode's count only as one of the four, at the pcs listed. -/
def fOK (q : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (match wordOf ins with | some w => !(vnW w || w == "ext") | none => true) &&
  (match localOf ins with
   | some x => !(x == "hf" || x == "nf" || x == "nm" || x == "m")
   | none => true) &&
  (ins.succs q).all (fun t => (decide (q ≤ 1) && t == q + 1) ||
    (decide (3 ≤ q) && decide (3 ≤ t) && decide (t ≤ 202))) &&
  (wordOf ins != some "vcnt" || ins == cntGet "root" || ins == cntGet "f" ||
    (ins == cntLoad && (q == 149 || q == 175 || q == 183 || q == 194)) ||
    (ins == cntCas && (q == 150 || q == 153 || q == 176 || q == 179 || q == 184 || q == 187 ||
      q == 195 || q == 198)) ||
    (ins == cntMake && q == 91))

def vAlignedB : Bool :=
  (List.range 596).all fun i =>
    match Vn.progL[i + 1]? with
    | some ins => progL[i + 6]? == some (shiftI 5 ins) && vOK (i + 1) ins
    | none => false

def fAlignedB : Bool :=
  (List.range 199).all fun i =>
    match Fsc.progAL[i + 3]? with
    | some ins => progL[i + 603]? == some (shiftI 600 ins) && fOK (i + 3) ins
    | none => false

set_option maxRecDepth 100000 in
theorem vAligned : vAlignedB = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem fAligned : fAlignedB = true := by decide +kernel

/-- vnode's instruction under the joined pc `p` of its round. -/
theorem v_at {p : Nat} (h1 : 6 ≤ p) (h2 : p ≤ 601) :
    ∃ ins, Vn.prog[p - 5]? = some ins ∧ progA[p]? = some (shiftI 5 ins) ∧ vOK (p - 5) ins = true := by
  have h := vAligned
  simp only [vAlignedB, List.all_eq_true, List.mem_range] at h
  have hi := h (p - 6) (by omega)
  have e1 : p - 6 + 1 = p - 5 := by omega
  have e2 : p - 6 + 6 = p := by omega
  rw [e1, e2] at hi
  rw [Vn.prog_eq, progA_eq]
  rcases hv : Vn.progL[p - 5]? with _ | ins
  · rw [hv] at hi; exact absurd hi (by simp)
  · rw [hv] at hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨ins, rfl, hi.1, hi.2⟩

/-- fscontext's instruction under the joined pc `p` of its round. -/
theorem f_at {p : Nat} (h1 : 603 ≤ p) (h2 : p ≤ 801) :
    ∃ ins, Fsc.progA[p - 600]? = some ins ∧ progA[p]? = some (shiftI 600 ins) ∧ fOK (p - 600) ins = true := by
  have h := fAligned
  simp only [fAlignedB, List.all_eq_true, List.mem_range] at h
  have hi := h (p - 603) (by omega)
  have e1 : p - 603 + 3 = p - 600 := by omega
  have e2 : p - 603 + 603 = p := by omega
  rw [e1, e2] at hi
  rw [Fsc.progA_eq, progA_eq]
  rcases hv : Fsc.progAL[p - 600]? with _ | ins
  · rw [hv] at hi; exact absurd hi (by simp)
  · rw [hv] at hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨ins, rfl, hi.1, hi.2⟩

theorem shiftI_zero (ins : Instr) : shiftI 0 ins = ins := by cases ins <;> rfl

/-- The CPU's start is fscontext's, where it was. -/
theorem f_at0 {p : Nat} (h : p ≤ 1) :
    ∃ ins, Fsc.progA[p]? = some ins ∧ progA[p]? = some (shiftI 0 ins) ∧ fOK p ins = true := by
  rw [Fsc.progA_eq, progA_eq]
  have : p = 0 ∨ p = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨_, rfl, rfl, by decide⟩
  · exact ⟨_, rfl, rfl, by decide⟩

/-! ## The views -/

/-- Inside vnode's round; inside fscontext's (the CPU's start is
fscontext's). The loop's own pcs (2 to 5 and 802) are neither. -/
def inV (p : Nat) : Prop := 6 ≤ p ∧ p ≤ 602
def inF (p : Nat) : Prop := p ≤ 1 ∨ (603 ≤ p ∧ p ≤ 801)

instance (p : Nat) : Decidable (inV p) := by unfold inV; infer_instance
instance (p : Nat) : Decidable (inF p) := by unfold inF; infer_instance

/-- What vnode's view keeps of a parked CPU's locals: its file, the
last file and mounts it named (which its bounds are about), and its
vnode hand unless the hand is fscontext's just now. -/
def keepV (hand : Bool) (l : String → Nat) : String → Nat := fun x =>
  if x = "hf" ∨ x = "nf" ∨ x = "nm" ∨ x = "m" then l x else if x = "hv" ∧ hand = true then l x else 0

/-- What fscontext's view keeps: its context, the contexts it last
named, the round's drops (empty at the top). -/
def keepF (l : String → Nat) : String → Nat := fun x =>
  if x = "tab" ∨ x = "pt" ∨ x = "pv" ∨ x = "nt" ∨ x = "fc" ∨ x = "src" then l x else 0

/-- A CPU as vnode's program sees it: itself inside vnode's round,
parked at the loop's top otherwise. -/
def viewV (c : Cpu) : Cpu :=
  if inV c.pc then { c with pc := c.pc - 5 } else { pc := 0, id := c.id, l := keepV (!decide (inF c.pc)) c.l }

/-- A CPU as fscontext's program sees it. -/
def viewF (c : Cpu) : Cpu :=
  if c.pc ≤ 1 then c else if 603 ≤ c.pc ∧ c.pc ≤ 801 then { c with pc := c.pc - 600 }
  else { pc := 2, id := c.id, l := keepF c.l }

/-- The references to `x` fscontext accounts for: the contexts' words
and what the CPUs hold in its view. -/
def fside (g : Store) (cf : Fin n → Cpu) (x : Nat) : Nat :=
  countBelow g "slot" x Fsc.SB + cpuSum cf (fun c => (Fsc.heldV c).count x)

/-- fscontext's view of a state: the count is what fscontext accounts
for. -/
def mkF (g : Store) (cf : Fin n → Cpu) (ctx : Nat → Ctxt) : Sys n :=
  { g := over (fun i _ => fside g cf i) "vcnt" g, cpu := cf, ctx := ctx }

/-- vnode's view of a state: `ext` is the filesystems' own references
and what fscontext accounts for. -/
def mkV (g : Store) (cv : Fin n → Cpu) (fs : Nat → Nat) (ctx : Nat → Ctxt) : Sys n :=
  { g := over (fun i a => a + fs i) "ext" g, cpu := cv, ctx := ctx }

def cfOf (s : Sys n) : Fin n → Cpu := fun c => viewF (s.cpu c)
def cvOf (s : Sys n) : Fin n → Cpu := fun c => viewV (s.cpu c)

def piF (s : Sys n) : Sys n := mkF s.g (cfOf s) s.ctx
def piV (s : Sys n) : Sys n := mkV s.g (cvOf s) (fside s.g (cfOf s)) s.ctx

/-- The joined invariant: each module's own, of its view; and the two
facts about the loop's own instructions. -/
structure Inv (s : Sys n) : Prop where
  pcB : ∀ c, (s.cpu c).pc ≤ 802
  fZ : ∀ c, ((s.cpu c).pc = 4 ∨ (s.cpu c).pc = 5) → (s.cpu c).l "f" = 0
  vn : Vn.Inv (piV s)
  fsc : Fsc.Inv (piF s)

/-! ## A module's invariant, carried to a view -/

theorem ctxWord_ne {w : String} (h : Fsc.ctxWord w) : w ≠ "vcnt" := by
  unfold Fsc.ctxWord at h; rcases h with h | h | h | h | h | h <;> (rw [h]; decide)

theorem vnWord_ne {w : String} (h : Vn.vnWord w) : w ≠ "ext" ∧ w ≠ "vcnt" := by
  unfold Vn.vnWord at h; rcases h with h | h | h | h | h | h | h <;> (rw [h]; decide)

/-- fscontext's invariant of a view put together from a state that
has it: CPUs it cannot tell apart, the context words the same. -/
theorem mkF_inv {S : Sys n} (h : Fsc.Inv S) (g : Store) (cf : Fin n → Cpu)
    (hc : ∀ c, Fsc.Eqv (S.cpu c) (cf c)) (hg : ∀ w i, Fsc.ctxWord w → g w i = S.g w i) :
    Fsc.Inv (mkF g cf S.ctx) := by
  refine h.regauge hc (fun w i hw => ?_) rfl (fun x _ => ?_)
  · simp only [mkF]; rw [over_ne _ _ _ (ctxWord_ne hw)]; exact hg w i hw
  · simp only [mkF]; rw [over_same, countBelow_over _ _ _ (by decide)]; rfl

/-- vnode's invariant of a view put together from a state that has
it: CPUs it cannot tell apart, the file and mount words the same, and
the joined count's equation. -/
theorem mkV_inv {S : Sys n} (h : Vn.Inv S) (g : Store) (cv : Fin n → Cpu) (fs : Nat → Nat)
    (hc : ∀ c, Vn.Eqv (S.cpu c) (cv c)) (hg : ∀ w i, Vn.vnWord w → g w i = S.g w i)
    (hv : ∀ x, 1 ≤ x → g "vcnt" x =
      g "ext" x + fs x + countBelow g "fv" x Vn.FB + countBelow g "mroot" x Vn.MB +
      countBelow g "mcov" x Vn.MB + cpuSum cv (fun c => (Vn.heldV c).count x)) :
    Vn.Inv (mkV g cv fs S.ctx) := by
  refine h.regauge hc (fun w i hw => ?_) rfl (fun x hx => ?_)
  · simp only [mkV]; rw [over_ne _ _ _ (vnWord_ne hw).1]; exact hg w i hw
  · simp only [mkV]
    rw [over_same, over_ne _ _ _ (by decide), countBelow_over _ _ _ (by decide),
      countBelow_over _ _ _ (by decide), countBelow_over _ _ _ (by decide)]
    have := hv x hx; omega

/-- The joined count, read off vnode's view. -/
theorem Inv.count {s : Sys n} (h : Inv s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x =
      s.g "ext" x + fside s.g (cfOf s) x + countBelow s.g "fv" x Vn.FB + countBelow s.g "mroot" x Vn.MB +
      countBelow s.g "mcov" x Vn.MB + cpuSum (cvOf s) (fun c => (Vn.heldV c).count x) := by
  have := h.vn.vcount x hx
  simp only [piV, mkV] at this
  rw [over_same, over_ne _ _ _ (by decide), countBelow_over _ _ _ (by decide),
    countBelow_over _ _ _ (by decide), countBelow_over _ _ _ (by decide)] at this
  omega

end Files.Vc
