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
/-- The program as a literal: pcs 6 to 444 are vnode.lean's 1 to 439,
pcs 445 to 643 fscontext.lean's 3 to 201. -/
def progL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 645,   -- 2
      .assign "f" (.lit 0),   -- 3
      .choose "side" (.lit 2),   -- 4
      .br (.eq (.var "side") (.lit 0)) 445,   -- 5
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
      .jmp 444,   -- 16
      .br (.eq (.var "op") (.lit 1)) 24,   -- 17
      .br (.ne (.var "hv") (.lit 0)) 23,   -- 18
      .assign "v" (.var "hv"),   -- 19
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 20
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 21
      .jmp 23,   -- 22
      .jmp 444,   -- 23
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
      .jmp 444,   -- 36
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
      .jmp 444,   -- 51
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
      .jmp 444,   -- 99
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
      .jmp 444,   -- 112
      .br (.eq (.var "op") (.lit 6)) 120,   -- 113
      .br (.ne (.var "hf") (.lit 0)) 119,   -- 114
      .assign "f" (.var "hf"),   -- 115
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 116
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 117
      .jmp 119,   -- 118
      .jmp 444,   -- 119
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
      .jmp 444,   -- 132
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
      .jmp 444,   -- 161
      .br (.eq (.var "op") (.lit 9)) 172,   -- 162
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 171,   -- 163
      .assign "f" (.var "hf"),   -- 164
      .load "x" (Ref.at "fv" (.var "f")),   -- 165
      .br (.ne (.var "x") (.sym "NULL" 0)) 169,   -- 166
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 167
      .jmp 169,   -- 168
      .assign "hv" (.var "x"),   -- 169
      .jmp 171,   -- 170
      .jmp 444,   -- 171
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
      .jmp 444,   -- 216
      .br (.eq (.var "op") (.lit 11)) 227,   -- 217
      .br (.eq (.var "hv") (.lit 0)) 226,   -- 218
      .choose "m" (.lit 3),   -- 219
      .load "x" (Ref.at "mroot" (.var "m")),   -- 220
      .br (.ne (.var "x") (.sym "NULL" 0)) 224,   -- 221
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 222
      .jmp 224,   -- 223
      .assign "hv" (.var "x"),   -- 224
      .jmp 226,   -- 225
      .jmp 444,   -- 226
      .br (.eq (.var "op") (.lit 12)) 237,   -- 227
      .br (.eq (.var "hv") (.lit 0)) 236,   -- 228
      .choose "m" (.lit 3),   -- 229
      .load "x" (Ref.at "mcov" (.var "m")),   -- 230
      .br (.ne (.var "x") (.sym "NULL" 0)) 234,   -- 231
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 232
      .jmp 234,   -- 233
      .assign "hv" (.var "x"),   -- 234
      .jmp 236,   -- 235
      .jmp 444,   -- 236
      .assign "ls" (.var "hv"),   -- 237
      .choose "lk" (.lit 2),   -- 238
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 254,   -- 239
      .choose "root" (.lit 4),   -- 240
      .br (.ne (.var "root") (.lit 0)) 244,   -- 241
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 242
      .jmp 244,   -- 243
      .br (.ne (.var "root") (.sym "NULL" 0)) 253,   -- 244
      .br (.ne (.var "ls") (.sym "NULL" 0)) 249,   -- 245
      .assign "start" (.var "ls"),   -- 246
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 247
      .jmp 252,   -- 248
      .choose "start" (.lit 3),   -- 249
      .assign "start" (.add (.var "start") (.lit 1)),   -- 250
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 251
      .jmp 253,   -- 252
      .jmp 264,   -- 253
      .choose "m" (.lit 3),   -- 254
      .load "x" (Ref.at "mroot" (.var "m")),   -- 255
      .br (.ne (.var "x") (.sym "NULL" 0)) 259,   -- 256
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 257
      .jmp 259,   -- 258
      .assign "root" (.var "x"),   -- 259
      .br (.ne (.var "root") (.sym "NULL" 0)) 264,   -- 260
      .assign "start" (.var "root"),   -- 261
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 262
      .jmp 264,   -- 263
      .br (.ne (.var "root") (.sym "NULL" 0)) 427,   -- 264
      .assign "cur" (.var "start"),   -- 265
      .choose "wk" (.lit 2),   -- 266
      .br (.ne (.var "wk") (.lit 0)) 280,   -- 267
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 268
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 269
      .br (.ne (.var "sn") (.var "ov")) 274,   -- 270
      .assign "ov" (.var "sn"),   -- 271
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 272
      .jmp 270,   -- 273
      .br (.eq (.var "ov") (.lit 1)) 277,   -- 274
      .prim "vnode_release(cur)",   -- 275
      .jmp 277,   -- 276
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 277
      .assign "cur" (.var "root"),   -- 278
      .jmp 280,   -- 279
      .br .tt 417,   -- 280
      .choose "wk" (.lit 5),   -- 281
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 287,   -- 282
      .assign "w" (.var "cur"),   -- 283
      .assign "r" (.lit 0),   -- 284
      .jmp 417,   -- 285
      .jmp 287,   -- 286
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 300,   -- 287
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 288
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 289
      .br (.ne (.var "sn") (.var "ov")) 294,   -- 290
      .assign "ov" (.var "sn"),   -- 291
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 292
      .jmp 290,   -- 293
      .br (.eq (.var "ov") (.lit 1)) 297,   -- 294
      .prim "vnode_release(cur)",   -- 295
      .jmp 297,   -- 296
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 297
      .jmp 417,   -- 298
      .jmp 300,   -- 299
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 313,   -- 300
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 301
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 302
      .br (.ne (.var "sn") (.var "ov")) 307,   -- 303
      .assign "ov" (.var "sn"),   -- 304
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 305
      .jmp 303,   -- 306
      .br (.eq (.var "ov") (.lit 1)) 310,   -- 307
      .prim "vnode_release(cur)",   -- 308
      .jmp 310,   -- 309
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 310
      .jmp 417,   -- 311
      .jmp 313,   -- 312
      .assign "dir" (.var "cur"),   -- 313
      .choose "sk" (.lit 4),   -- 314
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 328,   -- 315
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 316
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 317
      .br (.ne (.var "sn") (.var "ov")) 322,   -- 318
      .assign "ov" (.var "sn"),   -- 319
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 320
      .jmp 318,   -- 321
      .br (.eq (.var "ov") (.lit 1)) 325,   -- 322
      .prim "vnode_release(dir)",   -- 323
      .jmp 325,   -- 324
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 325
      .jmp 395,   -- 326
      .jmp 328,   -- 327
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 333,   -- 328
      .assign "w" (.var "dir"),   -- 329
      .assign "r" (.lit 0),   -- 330
      .jmp 395,   -- 331
      .jmp 333,   -- 332
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 357,   -- 333
      .choose "m" (.lit 3),   -- 334
      .br (.ne (.var "m") (.sym "NULL" 0)) 356,   -- 335
      .load "x" (Ref.at "mcov" (.var "m")),   -- 336
      .br (.ne (.var "x") (.sym "NULL" 0)) 340,   -- 337
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 338
      .jmp 340,   -- 339
      .assign "c" (.var "x"),   -- 340
      .br (.ne (.var "c") (.sym "NULL" 0)) 354,   -- 341
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 342
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 343
      .br (.ne (.var "sn") (.var "ov")) 348,   -- 344
      .assign "ov" (.var "sn"),   -- 345
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 346
      .jmp 344,   -- 347
      .br (.eq (.var "ov") (.lit 1)) 351,   -- 348
      .prim "vnode_release(dir)",   -- 349
      .jmp 351,   -- 350
      .assign "dir" (.var "c"),   -- 351
      .choose "m" (.lit 3),   -- 352
      .jmp 355,   -- 353
      .assign "m" (.sym "NULL" 0),   -- 354
      .jmp 335,   -- 355
      .jmp 357,   -- 356
      .choose "w" (.lit 4),   -- 357
      .br (.ne (.var "w") (.lit 0)) 362,   -- 358
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 359
      .assign "r" (.lit 0),   -- 360
      .jmp 363,   -- 361
      .assign "r" (.lit 1),   -- 362
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 363
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 364
      .br (.ne (.var "sn") (.var "ov")) 369,   -- 365
      .assign "ov" (.var "sn"),   -- 366
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 367
      .jmp 365,   -- 368
      .br (.eq (.var "ov") (.lit 1)) 372,   -- 369
      .prim "vnode_release(dir)",   -- 370
      .jmp 372,   -- 371
      .br (.ne (.var "r") (.lit 0)) 375,   -- 372
      .jmp 395,   -- 373
      .jmp 375,   -- 374
      .choose "m" (.lit 3),   -- 375
      .br (.ne (.var "m") (.sym "NULL" 0)) 395,   -- 376
      .load "x" (Ref.at "mroot" (.var "m")),   -- 377
      .br (.ne (.var "x") (.sym "NULL" 0)) 381,   -- 378
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 379
      .jmp 381,   -- 380
      .assign "c" (.var "x"),   -- 381
      .br (.ne (.var "c") (.sym "NULL" 0)) 394,   -- 382
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 383
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 384
      .br (.ne (.var "sn") (.var "ov")) 389,   -- 385
      .assign "ov" (.var "sn"),   -- 386
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 387
      .jmp 385,   -- 388
      .br (.eq (.var "ov") (.lit 1)) 392,   -- 389
      .prim "vnode_release(w)",   -- 390
      .jmp 392,   -- 391
      .assign "w" (.var "c"),   -- 392
      .jmp 394,   -- 393
      .jmp 395,   -- 394
      .br (.ne (.var "r") (.lit 0)) 398,   -- 395
      .jmp 417,   -- 396
      .jmp 398,   -- 397
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 415,   -- 398
      .choose "nd" (.lit 2),   -- 399
      .br (.ne (.var "nd") (.lit 0)) 413,   -- 400
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 401
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 402
      .br (.ne (.var "sn") (.var "ov")) 407,   -- 403
      .assign "ov" (.var "sn"),   -- 404
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 405
      .jmp 403,   -- 406
      .br (.eq (.var "ov") (.lit 1)) 410,   -- 407
      .prim "vnode_release(w)",   -- 408
      .jmp 410,   -- 409
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 410
      .jmp 417,   -- 411
      .jmp 414,   -- 412
      .jmp 417,   -- 413
      .jmp 415,   -- 414
      .assign "cur" (.var "w"),   -- 415
      .jmp 280,   -- 416
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 417
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 418
      .br (.ne (.var "sn") (.var "ov")) 423,   -- 419
      .assign "ov" (.var "sn"),   -- 420
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 421
      .jmp 419,   -- 422
      .br (.eq (.var "ov") (.lit 1)) 426,   -- 423
      .prim "vnode_release(root)",   -- 424
      .jmp 426,   -- 425
      .jmp 428,   -- 426
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 427
      .br (.ne (.var "ls") (.sym "NULL" 0)) 441,   -- 428
      .assign "v" (.var "hv"),   -- 429
      .assign "hv" (.lit 0),   -- 430
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 431
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 432
      .br (.ne (.var "sn") (.var "ov")) 437,   -- 433
      .assign "ov" (.var "sn"),   -- 434
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 435
      .jmp 433,   -- 436
      .br (.eq (.var "ov") (.lit 1)) 440,   -- 437
      .prim "vnode_release(v)",   -- 438
      .jmp 440,   -- 439
      .jmp 441,   -- 440
      .br (.eq (.var "r") (.lit 0)) 444,   -- 441
      .assign "hv" (.var "w"),   -- 442
      .jmp 444,   -- 443
      .jmp 644,   -- 444
      .choose "op" (.lit 10),   -- 445
      .br (.eq (.var "op") (.lit 0)) 468,   -- 446
      .br (.and (.eq (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 467,   -- 447
      .assign "root" (.var "hv"),   -- 448
      .choose "nt" (.lit 4),   -- 449
      .br (.ne (.var "nt") (.lit 0)) 457,   -- 450
      .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 451
      .br (.eq (.var "ok") (.lit 0)) 455,   -- 452
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 453
      .jmp 456,   -- 454
      .assign "nt" (.lit 0),   -- 455
      .jmp 457,   -- 456
      .br (.eq (.var "nt") (.sym "NULL" 0)) 460,   -- 457
      .jmp 465,   -- 458
      .jmp 460,   -- 459
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 460
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "root"),   -- 461
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 462
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "root"),   -- 463
      .store (Ref.at "umask" (.var "nt")) (.sym "022" 18),   -- 464
      .assign "tab" (.var "nt"),   -- 465
      .jmp 467,   -- 466
      .jmp 604,   -- 467
      .br (.eq (.var "op") (.lit 1)) 508,   -- 468
      .br (.ne (.var "tab") (.lit 0)) 507,   -- 469
      .assign "src" (.var "tab"),   -- 470
      .choose "nt" (.lit 4),   -- 471
      .br (.ne (.var "nt") (.lit 0)) 479,   -- 472
      .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 473
      .br (.eq (.var "ok") (.lit 0)) 477,   -- 474
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 475
      .jmp 478,   -- 476
      .assign "nt" (.lit 0),   -- 477
      .jmp 479,   -- 478
      .br (.eq (.var "nt") (.sym "NULL" 0)) 482,   -- 479
      .jmp 500,   -- 480
      .jmp 482,   -- 481
      .assign "l" (.var "src"),   -- 482
      .assign "me" .cpu,   -- 483
      .load "self" (Ref.at "current" (.var "me")),   -- 484
      .br .tt 491,   -- 485
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 486
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 490,   -- 487
      .jmp 491,   -- 488
      .jmp 490,   -- 489
      .jmp 485,   -- 490
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 0))),   -- 491
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 492
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "f"),   -- 493
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 1))),   -- 494
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 495
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "f"),   -- 496
      .load "e" (Ref.at "umask" (.var "src")),   -- 497
      .store (Ref.at "umask" (.var "nt")) (.var "e"),   -- 498
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 499
      .br (.ne (.var "nt") (.lit 0)) 506,   -- 500
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 501
      .br (.ne (.var "bx") (.lit 0)) 505,   -- 502
      .assign "pt" (.var "nt"),   -- 503
      .jmp 505,   -- 504
      .jmp 506,   -- 505
      .jmp 507,   -- 506
      .jmp 604,   -- 507
      .br (.eq (.var "op") (.lit 2)) 518,   -- 508
      .br (.ne (.var "tab") (.lit 0)) 517,   -- 509
      .assign "fc" (.var "tab"),   -- 510
      .fetchAdd "_" (Ref.at "refs" (.var "fc")) (.lit 1),   -- 511
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 512
      .br (.ne (.var "bx") (.lit 0)) 516,   -- 513
      .assign "pt" (.var "tab"),   -- 514
      .jmp 516,   -- 515
      .jmp 517,   -- 516
      .jmp 604,   -- 517
      .br (.eq (.var "op") (.lit 3)) 523,   -- 518
      .br (.eq (.var "tab") (.lit 0)) 522,   -- 519
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 520
      .jmp 522,   -- 521
      .jmp 604,   -- 522
      .br (.eq (.var "op") (.lit 4)) 529,   -- 523
      .br (.ne (.var "tab") (.lit 0)) 528,   -- 524
      .assign "pt" (.var "tab"),   -- 525
      .assign "tab" (.lit 0),   -- 526
      .jmp 528,   -- 527
      .jmp 604,   -- 528
      .br (.eq (.var "op") (.lit 5)) 539,   -- 529
      .br (.eq (.var "hv") (.lit 0)) 538,   -- 530
      .choose "mv" (.lit 3),   -- 531
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 532
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 533
      .br (.eq (.var "ok") (.lit 0)) 537,   -- 534
      .assign "hv" (.var "mv"),   -- 535
      .jmp 537,   -- 536
      .jmp 538,   -- 537
      .jmp 604,   -- 538
      .br (.eq (.var "op") (.lit 6)) 557,   -- 539
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 556,   -- 540
      .assign "fc" (.var "tab"),   -- 541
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
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 552
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 553
      .assign "hv" (.var "f"),   -- 554
      .jmp 556,   -- 555
      .jmp 604,   -- 556
      .br (.eq (.var "op") (.lit 7)) 575,   -- 557
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 574,   -- 558
      .assign "fc" (.var "tab"),   -- 559
      .assign "l" (.var "fc"),   -- 560
      .assign "me" .cpu,   -- 561
      .load "self" (Ref.at "current" (.var "me")),   -- 562
      .br .tt 569,   -- 563
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 564
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 568,   -- 565
      .jmp 569,   -- 566
      .jmp 568,   -- 567
      .jmp 563,   -- 568
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 569
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 570
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 571
      .assign "hv" (.var "f"),   -- 572
      .jmp 574,   -- 573
      .jmp 604,   -- 574
      .br (.eq (.var "op") (.lit 8)) 600,   -- 575
      .br (.and (.ne (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 599,   -- 576
      .assign "fc" (.var "tab"),   -- 577
      .assign "nv" (.var "hv"),   -- 578
      .assign "l" (.var "fc"),   -- 579
      .assign "me" .cpu,   -- 580
      .load "self" (Ref.at "current" (.var "me")),   -- 581
      .br .tt 588,   -- 582
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 583
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 587,   -- 584
      .jmp 588,   -- 585
      .jmp 587,   -- 586
      .jmp 582,   -- 587
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 588
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.var "nv"),   -- 589
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 590
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 591
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 592
      .br (.ne (.var "sn") (.var "ov")) 597,   -- 593
      .assign "ov" (.var "sn"),   -- 594
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 595
      .jmp 593,   -- 596
      .assign "hv" (.lit 0),   -- 597
      .jmp 599,   -- 598
      .jmp 604,   -- 599
      .br (.ne (.var "hv") (.lit 0)) 604,   -- 600
      .assign "pv" (.var "hv"),   -- 601
      .assign "hv" (.lit 0),   -- 602
      .jmp 604,   -- 603
      .br (.ne (.var "pt") (.lit 0)) 634,   -- 604
      .assign "fc" (.var "pt"),   -- 605
      .load "ov" (Ref.at "refs" (.var "fc")),   -- 606
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 607
      .br (.ne (.var "sn") (.var "ov")) 612,   -- 608
      .assign "ov" (.var "sn"),   -- 609
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 610
      .jmp 608,   -- 611
      .br (.ne (.var "ov") (.lit 1)) 615,   -- 612
      .jmp 632,   -- 613
      .jmp 615,   -- 614
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 615
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))) (.sym "NULL" 0),   -- 616
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 617
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 618
      .br (.ne (.var "sn") (.var "ov")) 623,   -- 619
      .assign "ov" (.var "sn"),   -- 620
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 621
      .jmp 619,   -- 622
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 623
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.sym "NULL" 0),   -- 624
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 625
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 626
      .br (.ne (.var "sn") (.var "ov")) 631,   -- 627
      .assign "ov" (.var "sn"),   -- 628
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 629
      .jmp 627,   -- 630
      .xchg "_" (Ref.at "clive" (.var "fc")) (.lit 0),   -- 631
      .assign "pt" (.lit 0),   -- 632
      .jmp 634,   -- 633
      .br (.ne (.var "pv") (.lit 0)) 644,   -- 634
      .assign "f" (.var "pv"),   -- 635
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 636
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 637
      .br (.ne (.var "sn") (.var "ov")) 642,   -- 638
      .assign "ov" (.var "sn"),   -- 639
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 640
      .jmp 638,   -- 641
      .assign "pv" (.lit 0),   -- 642
      .jmp 644,   -- 643
      .jmp 2   -- 644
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
  (ins.succs q).all (fun t => decide (1 ≤ t) && decide (t ≤ 439)) &&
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
  (List.range 438).all fun i =>
    match Vn.progL[i + 1]? with
    | some ins => progL[i + 6]? == some (shiftI 5 ins) && vOK (i + 1) ins
    | none => false

def fAlignedB : Bool :=
  (List.range 199).all fun i =>
    match Fsc.progAL[i + 3]? with
    | some ins => progL[i + 445]? == some (shiftI 442 ins) && fOK (i + 3) ins
    | none => false

set_option maxRecDepth 100000 in
theorem vAligned : vAlignedB = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem fAligned : fAlignedB = true := by decide +kernel

/-- vnode's instruction under the joined pc `p` of its round. -/
theorem v_at {p : Nat} (h1 : 6 ≤ p) (h2 : p ≤ 443) :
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
theorem f_at {p : Nat} (h1 : 445 ≤ p) (h2 : p ≤ 643) :
    ∃ ins, Fsc.progA[p - 442]? = some ins ∧ progA[p]? = some (shiftI 442 ins) ∧ fOK (p - 442) ins = true := by
  have h := fAligned
  simp only [fAlignedB, List.all_eq_true, List.mem_range] at h
  have hi := h (p - 445) (by omega)
  have e1 : p - 445 + 3 = p - 442 := by omega
  have e2 : p - 445 + 445 = p := by omega
  rw [e1, e2] at hi
  rw [Fsc.progA_eq, progA_eq]
  rcases hv : Fsc.progAL[p - 442]? with _ | ins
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
fscontext's). The loop's own pcs (2 to 5 and 644) are neither. -/
def inV (p : Nat) : Prop := 6 ≤ p ∧ p ≤ 444
def inF (p : Nat) : Prop := p ≤ 1 ∨ (445 ≤ p ∧ p ≤ 643)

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
  if c.pc ≤ 1 then c else if 445 ≤ c.pc ∧ c.pc ≤ 643 then { c with pc := c.pc - 442 }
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
  pcB : ∀ c, (s.cpu c).pc ≤ 644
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
