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
/-- The program as a literal: pcs 6 to 407 are vnode.lean's 1 to 402,
pcs 408 to 606 fscontext.lean's 3 to 201. -/
def progL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 608,   -- 2
      .assign "f" (.lit 0),   -- 3
      .choose "side" (.lit 2),   -- 4
      .br (.eq (.var "side") (.lit 0)) 408,   -- 5
      .choose "op" (.lit 14),   -- 6
      .br (.eq (.var "op") (.lit 0)) 17,   -- 7
      .br (.eq (.var "hv") (.lit 0)) 16,   -- 8
      .choose "mv" (.lit 3),   -- 9
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 10
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 11
      .br (.eq (.var "ok") (.lit 0)) 15,   -- 12
      .assign "hv" (.var "mv"),   -- 13
      .jmp 15,   -- 14
      .jmp 16,   -- 15
      .jmp 407,   -- 16
      .br (.eq (.var "op") (.lit 1)) 24,   -- 17
      .br (.ne (.var "hv") (.lit 0)) 23,   -- 18
      .assign "v" (.var "hv"),   -- 19
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 20
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 21
      .jmp 23,   -- 22
      .jmp 407,   -- 23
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
      .jmp 407,   -- 36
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
      .jmp 407,   -- 51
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
      .jmp 407,   -- 99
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
      .jmp 407,   -- 112
      .br (.eq (.var "op") (.lit 6)) 120,   -- 113
      .br (.ne (.var "hf") (.lit 0)) 119,   -- 114
      .assign "f" (.var "hf"),   -- 115
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 116
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 117
      .jmp 119,   -- 118
      .jmp 407,   -- 119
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
      .jmp 407,   -- 132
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
      .jmp 407,   -- 161
      .br (.eq (.var "op") (.lit 9)) 172,   -- 162
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 171,   -- 163
      .assign "f" (.var "hf"),   -- 164
      .load "x" (Ref.at "fv" (.var "f")),   -- 165
      .br (.ne (.var "x") (.sym "NULL" 0)) 169,   -- 166
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 167
      .jmp 169,   -- 168
      .assign "hv" (.var "x"),   -- 169
      .jmp 171,   -- 170
      .jmp 407,   -- 171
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
      .jmp 407,   -- 216
      .br (.eq (.var "op") (.lit 11)) 227,   -- 217
      .br (.eq (.var "hv") (.lit 0)) 226,   -- 218
      .choose "m" (.lit 3),   -- 219
      .load "x" (Ref.at "mroot" (.var "m")),   -- 220
      .br (.ne (.var "x") (.sym "NULL" 0)) 224,   -- 221
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 222
      .jmp 224,   -- 223
      .assign "hv" (.var "x"),   -- 224
      .jmp 226,   -- 225
      .jmp 407,   -- 226
      .br (.eq (.var "op") (.lit 12)) 237,   -- 227
      .br (.eq (.var "hv") (.lit 0)) 236,   -- 228
      .choose "m" (.lit 3),   -- 229
      .load "x" (Ref.at "mcov" (.var "m")),   -- 230
      .br (.ne (.var "x") (.sym "NULL" 0)) 234,   -- 231
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 232
      .jmp 234,   -- 233
      .assign "hv" (.var "x"),   -- 234
      .jmp 236,   -- 235
      .jmp 407,   -- 236
      .br (.ne (.var "hv") (.lit 0)) 407,   -- 237
      .assign "root" (.var "hv"),   -- 238
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 239
      .assign "start" (.var "root"),   -- 240
      .assign "cur" (.var "start"),   -- 241
      .choose "wk" (.lit 2),   -- 242
      .br (.ne (.var "wk") (.lit 0)) 256,   -- 243
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 244
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 245
      .br (.ne (.var "sn") (.var "ov")) 250,   -- 246
      .assign "ov" (.var "sn"),   -- 247
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 248
      .jmp 246,   -- 249
      .br (.eq (.var "ov") (.lit 1)) 253,   -- 250
      .prim "vnode_release(cur)",   -- 251
      .jmp 253,   -- 252
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 253
      .assign "cur" (.var "root"),   -- 254
      .jmp 256,   -- 255
      .br .tt 393,   -- 256
      .choose "wk" (.lit 5),   -- 257
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 263,   -- 258
      .assign "w" (.var "cur"),   -- 259
      .assign "r" (.lit 0),   -- 260
      .jmp 393,   -- 261
      .jmp 263,   -- 262
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 276,   -- 263
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 264
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 265
      .br (.ne (.var "sn") (.var "ov")) 270,   -- 266
      .assign "ov" (.var "sn"),   -- 267
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 268
      .jmp 266,   -- 269
      .br (.eq (.var "ov") (.lit 1)) 273,   -- 270
      .prim "vnode_release(cur)",   -- 271
      .jmp 273,   -- 272
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 273
      .jmp 393,   -- 274
      .jmp 276,   -- 275
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 289,   -- 276
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 277
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 278
      .br (.ne (.var "sn") (.var "ov")) 283,   -- 279
      .assign "ov" (.var "sn"),   -- 280
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 281
      .jmp 279,   -- 282
      .br (.eq (.var "ov") (.lit 1)) 286,   -- 283
      .prim "vnode_release(cur)",   -- 284
      .jmp 286,   -- 285
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 286
      .jmp 393,   -- 287
      .jmp 289,   -- 288
      .assign "dir" (.var "cur"),   -- 289
      .choose "sk" (.lit 4),   -- 290
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 304,   -- 291
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 292
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 293
      .br (.ne (.var "sn") (.var "ov")) 298,   -- 294
      .assign "ov" (.var "sn"),   -- 295
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 296
      .jmp 294,   -- 297
      .br (.eq (.var "ov") (.lit 1)) 301,   -- 298
      .prim "vnode_release(dir)",   -- 299
      .jmp 301,   -- 300
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 301
      .jmp 371,   -- 302
      .jmp 304,   -- 303
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 309,   -- 304
      .assign "w" (.var "dir"),   -- 305
      .assign "r" (.lit 0),   -- 306
      .jmp 371,   -- 307
      .jmp 309,   -- 308
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 333,   -- 309
      .choose "m" (.lit 3),   -- 310
      .br (.ne (.var "m") (.sym "NULL" 0)) 332,   -- 311
      .load "x" (Ref.at "mcov" (.var "m")),   -- 312
      .br (.ne (.var "x") (.sym "NULL" 0)) 316,   -- 313
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 314
      .jmp 316,   -- 315
      .assign "c" (.var "x"),   -- 316
      .br (.ne (.var "c") (.sym "NULL" 0)) 330,   -- 317
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 318
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 319
      .br (.ne (.var "sn") (.var "ov")) 324,   -- 320
      .assign "ov" (.var "sn"),   -- 321
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 322
      .jmp 320,   -- 323
      .br (.eq (.var "ov") (.lit 1)) 327,   -- 324
      .prim "vnode_release(dir)",   -- 325
      .jmp 327,   -- 326
      .assign "dir" (.var "c"),   -- 327
      .choose "m" (.lit 3),   -- 328
      .jmp 331,   -- 329
      .assign "m" (.sym "NULL" 0),   -- 330
      .jmp 311,   -- 331
      .jmp 333,   -- 332
      .choose "w" (.lit 4),   -- 333
      .br (.ne (.var "w") (.lit 0)) 338,   -- 334
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 335
      .assign "r" (.lit 0),   -- 336
      .jmp 339,   -- 337
      .assign "r" (.lit 1),   -- 338
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 339
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 340
      .br (.ne (.var "sn") (.var "ov")) 345,   -- 341
      .assign "ov" (.var "sn"),   -- 342
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 343
      .jmp 341,   -- 344
      .br (.eq (.var "ov") (.lit 1)) 348,   -- 345
      .prim "vnode_release(dir)",   -- 346
      .jmp 348,   -- 347
      .br (.ne (.var "r") (.lit 0)) 351,   -- 348
      .jmp 371,   -- 349
      .jmp 351,   -- 350
      .choose "m" (.lit 3),   -- 351
      .br (.ne (.var "m") (.sym "NULL" 0)) 371,   -- 352
      .load "x" (Ref.at "mroot" (.var "m")),   -- 353
      .br (.ne (.var "x") (.sym "NULL" 0)) 357,   -- 354
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 355
      .jmp 357,   -- 356
      .assign "c" (.var "x"),   -- 357
      .br (.ne (.var "c") (.sym "NULL" 0)) 370,   -- 358
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 359
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 360
      .br (.ne (.var "sn") (.var "ov")) 365,   -- 361
      .assign "ov" (.var "sn"),   -- 362
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 363
      .jmp 361,   -- 364
      .br (.eq (.var "ov") (.lit 1)) 368,   -- 365
      .prim "vnode_release(w)",   -- 366
      .jmp 368,   -- 367
      .assign "w" (.var "c"),   -- 368
      .jmp 370,   -- 369
      .jmp 371,   -- 370
      .br (.ne (.var "r") (.lit 0)) 374,   -- 371
      .jmp 393,   -- 372
      .jmp 374,   -- 373
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 391,   -- 374
      .choose "nd" (.lit 2),   -- 375
      .br (.ne (.var "nd") (.lit 0)) 389,   -- 376
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 377
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 378
      .br (.ne (.var "sn") (.var "ov")) 383,   -- 379
      .assign "ov" (.var "sn"),   -- 380
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 381
      .jmp 379,   -- 382
      .br (.eq (.var "ov") (.lit 1)) 386,   -- 383
      .prim "vnode_release(w)",   -- 384
      .jmp 386,   -- 385
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 386
      .jmp 393,   -- 387
      .jmp 390,   -- 388
      .jmp 393,   -- 389
      .jmp 391,   -- 390
      .assign "cur" (.var "w"),   -- 391
      .jmp 256,   -- 392
      .br (.eq (.var "r") (.lit 0)) 406,   -- 393
      .assign "v" (.var "hv"),   -- 394
      .assign "hv" (.var "w"),   -- 395
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 396
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 397
      .br (.ne (.var "sn") (.var "ov")) 402,   -- 398
      .assign "ov" (.var "sn"),   -- 399
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 400
      .jmp 398,   -- 401
      .br (.eq (.var "ov") (.lit 1)) 405,   -- 402
      .prim "vnode_release(v)",   -- 403
      .jmp 405,   -- 404
      .jmp 406,   -- 405
      .jmp 407,   -- 406
      .jmp 607,   -- 407
      .choose "op" (.lit 10),   -- 408
      .br (.eq (.var "op") (.lit 0)) 431,   -- 409
      .br (.and (.eq (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 430,   -- 410
      .assign "root" (.var "hv"),   -- 411
      .choose "nt" (.lit 4),   -- 412
      .br (.ne (.var "nt") (.lit 0)) 420,   -- 413
      .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 414
      .br (.eq (.var "ok") (.lit 0)) 418,   -- 415
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 416
      .jmp 419,   -- 417
      .assign "nt" (.lit 0),   -- 418
      .jmp 420,   -- 419
      .br (.eq (.var "nt") (.sym "NULL" 0)) 423,   -- 420
      .jmp 428,   -- 421
      .jmp 423,   -- 422
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 423
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "root"),   -- 424
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 425
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "root"),   -- 426
      .store (Ref.at "umask" (.var "nt")) (.sym "022" 18),   -- 427
      .assign "tab" (.var "nt"),   -- 428
      .jmp 430,   -- 429
      .jmp 567,   -- 430
      .br (.eq (.var "op") (.lit 1)) 471,   -- 431
      .br (.ne (.var "tab") (.lit 0)) 470,   -- 432
      .assign "src" (.var "tab"),   -- 433
      .choose "nt" (.lit 4),   -- 434
      .br (.ne (.var "nt") (.lit 0)) 442,   -- 435
      .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 436
      .br (.eq (.var "ok") (.lit 0)) 440,   -- 437
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 438
      .jmp 441,   -- 439
      .assign "nt" (.lit 0),   -- 440
      .jmp 442,   -- 441
      .br (.eq (.var "nt") (.sym "NULL" 0)) 445,   -- 442
      .jmp 463,   -- 443
      .jmp 445,   -- 444
      .assign "l" (.var "src"),   -- 445
      .assign "me" .cpu,   -- 446
      .load "self" (Ref.at "current" (.var "me")),   -- 447
      .br .tt 454,   -- 448
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 449
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 453,   -- 450
      .jmp 454,   -- 451
      .jmp 453,   -- 452
      .jmp 448,   -- 453
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 0))),   -- 454
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 455
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "f"),   -- 456
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 1))),   -- 457
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 458
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "f"),   -- 459
      .load "e" (Ref.at "umask" (.var "src")),   -- 460
      .store (Ref.at "umask" (.var "nt")) (.var "e"),   -- 461
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 462
      .br (.ne (.var "nt") (.lit 0)) 469,   -- 463
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 464
      .br (.ne (.var "bx") (.lit 0)) 468,   -- 465
      .assign "pt" (.var "nt"),   -- 466
      .jmp 468,   -- 467
      .jmp 469,   -- 468
      .jmp 470,   -- 469
      .jmp 567,   -- 470
      .br (.eq (.var "op") (.lit 2)) 481,   -- 471
      .br (.ne (.var "tab") (.lit 0)) 480,   -- 472
      .assign "fc" (.var "tab"),   -- 473
      .fetchAdd "_" (Ref.at "refs" (.var "fc")) (.lit 1),   -- 474
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 475
      .br (.ne (.var "bx") (.lit 0)) 479,   -- 476
      .assign "pt" (.var "tab"),   -- 477
      .jmp 479,   -- 478
      .jmp 480,   -- 479
      .jmp 567,   -- 480
      .br (.eq (.var "op") (.lit 3)) 486,   -- 481
      .br (.eq (.var "tab") (.lit 0)) 485,   -- 482
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 483
      .jmp 485,   -- 484
      .jmp 567,   -- 485
      .br (.eq (.var "op") (.lit 4)) 492,   -- 486
      .br (.ne (.var "tab") (.lit 0)) 491,   -- 487
      .assign "pt" (.var "tab"),   -- 488
      .assign "tab" (.lit 0),   -- 489
      .jmp 491,   -- 490
      .jmp 567,   -- 491
      .br (.eq (.var "op") (.lit 5)) 502,   -- 492
      .br (.eq (.var "hv") (.lit 0)) 501,   -- 493
      .choose "mv" (.lit 3),   -- 494
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 495
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 496
      .br (.eq (.var "ok") (.lit 0)) 500,   -- 497
      .assign "hv" (.var "mv"),   -- 498
      .jmp 500,   -- 499
      .jmp 501,   -- 500
      .jmp 567,   -- 501
      .br (.eq (.var "op") (.lit 6)) 520,   -- 502
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 519,   -- 503
      .assign "fc" (.var "tab"),   -- 504
      .assign "l" (.var "fc"),   -- 505
      .assign "me" .cpu,   -- 506
      .load "self" (Ref.at "current" (.var "me")),   -- 507
      .br .tt 514,   -- 508
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 509
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 513,   -- 510
      .jmp 514,   -- 511
      .jmp 513,   -- 512
      .jmp 508,   -- 513
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 514
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 515
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 516
      .assign "hv" (.var "f"),   -- 517
      .jmp 519,   -- 518
      .jmp 567,   -- 519
      .br (.eq (.var "op") (.lit 7)) 538,   -- 520
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 537,   -- 521
      .assign "fc" (.var "tab"),   -- 522
      .assign "l" (.var "fc"),   -- 523
      .assign "me" .cpu,   -- 524
      .load "self" (Ref.at "current" (.var "me")),   -- 525
      .br .tt 532,   -- 526
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 527
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 531,   -- 528
      .jmp 532,   -- 529
      .jmp 531,   -- 530
      .jmp 526,   -- 531
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 532
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 533
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 534
      .assign "hv" (.var "f"),   -- 535
      .jmp 537,   -- 536
      .jmp 567,   -- 537
      .br (.eq (.var "op") (.lit 8)) 563,   -- 538
      .br (.and (.ne (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 562,   -- 539
      .assign "fc" (.var "tab"),   -- 540
      .assign "nv" (.var "hv"),   -- 541
      .assign "l" (.var "fc"),   -- 542
      .assign "me" .cpu,   -- 543
      .load "self" (Ref.at "current" (.var "me")),   -- 544
      .br .tt 551,   -- 545
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 546
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 550,   -- 547
      .jmp 551,   -- 548
      .jmp 550,   -- 549
      .jmp 545,   -- 550
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 551
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.var "nv"),   -- 552
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 553
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 554
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 555
      .br (.ne (.var "sn") (.var "ov")) 560,   -- 556
      .assign "ov" (.var "sn"),   -- 557
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 558
      .jmp 556,   -- 559
      .assign "hv" (.lit 0),   -- 560
      .jmp 562,   -- 561
      .jmp 567,   -- 562
      .br (.ne (.var "hv") (.lit 0)) 567,   -- 563
      .assign "pv" (.var "hv"),   -- 564
      .assign "hv" (.lit 0),   -- 565
      .jmp 567,   -- 566
      .br (.ne (.var "pt") (.lit 0)) 597,   -- 567
      .assign "fc" (.var "pt"),   -- 568
      .load "ov" (Ref.at "refs" (.var "fc")),   -- 569
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 570
      .br (.ne (.var "sn") (.var "ov")) 575,   -- 571
      .assign "ov" (.var "sn"),   -- 572
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 573
      .jmp 571,   -- 574
      .br (.ne (.var "ov") (.lit 1)) 578,   -- 575
      .jmp 595,   -- 576
      .jmp 578,   -- 577
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 578
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))) (.sym "NULL" 0),   -- 579
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 580
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 581
      .br (.ne (.var "sn") (.var "ov")) 586,   -- 582
      .assign "ov" (.var "sn"),   -- 583
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 584
      .jmp 582,   -- 585
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 586
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.sym "NULL" 0),   -- 587
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 588
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 589
      .br (.ne (.var "sn") (.var "ov")) 594,   -- 590
      .assign "ov" (.var "sn"),   -- 591
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 592
      .jmp 590,   -- 593
      .xchg "_" (Ref.at "clive" (.var "fc")) (.lit 0),   -- 594
      .assign "pt" (.lit 0),   -- 595
      .jmp 597,   -- 596
      .br (.ne (.var "pv") (.lit 0)) 607,   -- 597
      .assign "f" (.var "pv"),   -- 598
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 599
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 600
      .br (.ne (.var "sn") (.var "ov")) 605,   -- 601
      .assign "ov" (.var "sn"),   -- 602
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 603
      .jmp 601,   -- 604
      .assign "pv" (.lit 0),   -- 605
      .jmp 607,   -- 606
      .jmp 2   -- 607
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
  (ins.succs q).all (fun t => decide (1 ≤ t) && decide (t ≤ 402)) &&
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
  (List.range 401).all fun i =>
    match Vn.progL[i + 1]? with
    | some ins => progL[i + 6]? == some (shiftI 5 ins) && vOK (i + 1) ins
    | none => false

def fAlignedB : Bool :=
  (List.range 199).all fun i =>
    match Fsc.progAL[i + 3]? with
    | some ins => progL[i + 408]? == some (shiftI 405 ins) && fOK (i + 3) ins
    | none => false

set_option maxRecDepth 100000 in
theorem vAligned : vAlignedB = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem fAligned : fAlignedB = true := by decide +kernel

/-- vnode's instruction under the joined pc `p` of its round. -/
theorem v_at {p : Nat} (h1 : 6 ≤ p) (h2 : p ≤ 406) :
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
theorem f_at {p : Nat} (h1 : 408 ≤ p) (h2 : p ≤ 606) :
    ∃ ins, Fsc.progA[p - 405]? = some ins ∧ progA[p]? = some (shiftI 405 ins) ∧ fOK (p - 405) ins = true := by
  have h := fAligned
  simp only [fAlignedB, List.all_eq_true, List.mem_range] at h
  have hi := h (p - 408) (by omega)
  have e1 : p - 408 + 3 = p - 405 := by omega
  have e2 : p - 408 + 408 = p := by omega
  rw [e1, e2] at hi
  rw [Fsc.progA_eq, progA_eq]
  rcases hv : Fsc.progAL[p - 405]? with _ | ins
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
fscontext's). The loop's own pcs (2 to 5 and 607) are neither. -/
def inV (p : Nat) : Prop := 6 ≤ p ∧ p ≤ 407
def inF (p : Nat) : Prop := p ≤ 1 ∨ (408 ≤ p ∧ p ≤ 606)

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
  if c.pc ≤ 1 then c else if 408 ≤ c.pc ∧ c.pc ≤ 606 then { c with pc := c.pc - 405 }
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
  pcB : ∀ c, (s.cpu c).pc ≤ 607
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
