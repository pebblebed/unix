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
/-- The program as a literal: pcs 6 to 702 are vnode.lean's 1 to 697,
pcs 703 to 906 fscontext.lean's 3 to 206. -/
def progL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 908,   -- 2
      .assign "f" (.lit 0),   -- 3
      .choose "side" (.lit 2),   -- 4
      .br (.eq (.var "side") (.lit 0)) 703,   -- 5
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
      .jmp 702,   -- 16
      .br (.eq (.var "op") (.lit 1)) 24,   -- 17
      .br (.ne (.var "hv") (.lit 0)) 23,   -- 18
      .assign "v" (.var "hv"),   -- 19
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 20
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 21
      .jmp 23,   -- 22
      .jmp 702,   -- 23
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
      .jmp 702,   -- 36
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
      .jmp 702,   -- 51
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
      .jmp 702,   -- 99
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
      .jmp 702,   -- 112
      .br (.eq (.var "op") (.lit 6)) 120,   -- 113
      .br (.ne (.var "hf") (.lit 0)) 119,   -- 114
      .assign "f" (.var "hf"),   -- 115
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 116
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 117
      .jmp 119,   -- 118
      .jmp 702,   -- 119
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
      .jmp 702,   -- 132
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
      .jmp 702,   -- 161
      .br (.eq (.var "op") (.lit 9)) 172,   -- 162
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 171,   -- 163
      .assign "f" (.var "hf"),   -- 164
      .load "x" (Ref.at "fv" (.var "f")),   -- 165
      .br (.ne (.var "x") (.sym "NULL" 0)) 169,   -- 166
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 167
      .jmp 169,   -- 168
      .assign "hv" (.var "x"),   -- 169
      .jmp 171,   -- 170
      .jmp 702,   -- 171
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
      .jmp 702,   -- 216
      .br (.eq (.var "op") (.lit 11)) 227,   -- 217
      .br (.eq (.var "hv") (.lit 0)) 226,   -- 218
      .choose "m" (.lit 3),   -- 219
      .load "x" (Ref.at "mroot" (.var "m")),   -- 220
      .br (.ne (.var "x") (.sym "NULL" 0)) 224,   -- 221
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 222
      .jmp 224,   -- 223
      .assign "hv" (.var "x"),   -- 224
      .jmp 226,   -- 225
      .jmp 702,   -- 226
      .br (.eq (.var "op") (.lit 12)) 237,   -- 227
      .br (.eq (.var "hv") (.lit 0)) 236,   -- 228
      .choose "m" (.lit 3),   -- 229
      .load "x" (Ref.at "mcov" (.var "m")),   -- 230
      .br (.ne (.var "x") (.sym "NULL" 0)) 234,   -- 231
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 232
      .jmp 234,   -- 233
      .assign "hv" (.var "x"),   -- 234
      .jmp 236,   -- 235
      .jmp 702,   -- 236
      .br (.eq (.var "op") (.lit 13)) 546,   -- 237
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
      .br (.ne (.var "root") (.sym "NULL" 0)) 528,   -- 265
      .assign "stk" (.lit 0),   -- 266
      .assign "cur" (.var "start"),   -- 267
      .assign "nl" (.lit 0),   -- 268
      .choose "wk" (.lit 2),   -- 269
      .br (.ne (.var "wk") (.lit 0)) 283,   -- 270
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 271
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 272
      .br (.ne (.var "sn") (.var "ov")) 277,   -- 273
      .assign "ov" (.var "sn"),   -- 274
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 275
      .jmp 273,   -- 276
      .br (.eq (.var "ov") (.lit 1)) 280,   -- 277
      .prim "vnode_release(cur)",   -- 278
      .jmp 280,   -- 279
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 280
      .assign "cur" (.var "root"),   -- 281
      .jmp 283,   -- 282
      .br .tt 497,   -- 283
      .choose "wk" (.lit 5),   -- 284
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 322,   -- 285
      .choose "lnk" (.lit 4),   -- 286
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 287
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 292,   -- 288
      .choose "lnk" (.lit 4),   -- 289
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 290
      .jmp 288,   -- 291
      .assign "stk" (.var "sq"),   -- 292
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 312,   -- 293
      .choose "nd" (.lit 2),   -- 294
      .br (.ne (.var "nd") (.lit 0)) 308,   -- 295
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 296
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 297
      .br (.ne (.var "sn") (.var "ov")) 302,   -- 298
      .assign "ov" (.var "sn"),   -- 299
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 300
      .jmp 298,   -- 301
      .br (.eq (.var "ov") (.lit 1)) 305,   -- 302
      .prim "vnode_release(cur)",   -- 303
      .jmp 305,   -- 304
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 305
      .jmp 497,   -- 306
      .jmp 311,   -- 307
      .assign "w" (.var "cur"),   -- 308
      .assign "r" (.lit 0),   -- 309
      .jmp 497,   -- 310
      .jmp 321,   -- 311
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 312
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 313
      .br (.ne (.var "sn") (.var "ov")) 318,   -- 314
      .assign "ov" (.var "sn"),   -- 315
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 316
      .jmp 314,   -- 317
      .br (.eq (.var "ov") (.lit 1)) 321,   -- 318
      .prim "vnode_release(lnk)",   -- 319
      .jmp 321,   -- 320
      .jmp 496,   -- 321
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 335,   -- 322
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 323
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 324
      .br (.ne (.var "sn") (.var "ov")) 329,   -- 325
      .assign "ov" (.var "sn"),   -- 326
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 327
      .jmp 325,   -- 328
      .br (.eq (.var "ov") (.lit 1)) 332,   -- 329
      .prim "vnode_release(cur)",   -- 330
      .jmp 332,   -- 331
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 332
      .jmp 497,   -- 333
      .jmp 335,   -- 334
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 348,   -- 335
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 336
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 337
      .br (.ne (.var "sn") (.var "ov")) 342,   -- 338
      .assign "ov" (.var "sn"),   -- 339
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 340
      .jmp 338,   -- 341
      .br (.eq (.var "ov") (.lit 1)) 345,   -- 342
      .prim "vnode_release(cur)",   -- 343
      .jmp 345,   -- 344
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 345
      .jmp 497,   -- 346
      .jmp 348,   -- 347
      .assign "dir" (.var "cur"),   -- 348
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 349
      .choose "sk" (.lit 4),   -- 350
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 364,   -- 351
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 352
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 353
      .br (.ne (.var "sn") (.var "ov")) 358,   -- 354
      .assign "ov" (.var "sn"),   -- 355
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 356
      .jmp 354,   -- 357
      .br (.eq (.var "ov") (.lit 1)) 361,   -- 358
      .prim "vnode_release(dir)",   -- 359
      .jmp 361,   -- 360
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 361
      .jmp 431,   -- 362
      .jmp 364,   -- 363
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 369,   -- 364
      .assign "w" (.var "dir"),   -- 365
      .assign "r" (.lit 0),   -- 366
      .jmp 431,   -- 367
      .jmp 369,   -- 368
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 393,   -- 369
      .choose "m" (.lit 3),   -- 370
      .br (.ne (.var "m") (.sym "NULL" 0)) 392,   -- 371
      .choose "x" (.lit 4),   -- 372
      .br (.ne (.var "x") (.sym "NULL" 0)) 376,   -- 373
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 374
      .jmp 376,   -- 375
      .assign "c" (.var "x"),   -- 376
      .br (.ne (.var "c") (.sym "NULL" 0)) 390,   -- 377
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 378
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 379
      .br (.ne (.var "sn") (.var "ov")) 384,   -- 380
      .assign "ov" (.var "sn"),   -- 381
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 382
      .jmp 380,   -- 383
      .br (.eq (.var "ov") (.lit 1)) 387,   -- 384
      .prim "vnode_release(dir)",   -- 385
      .jmp 387,   -- 386
      .assign "dir" (.var "c"),   -- 387
      .choose "m" (.lit 3),   -- 388
      .jmp 391,   -- 389
      .assign "m" (.sym "NULL" 0),   -- 390
      .jmp 371,   -- 391
      .jmp 393,   -- 392
      .choose "w" (.lit 4),   -- 393
      .br (.ne (.var "w") (.lit 0)) 398,   -- 394
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 395
      .assign "r" (.lit 0),   -- 396
      .jmp 399,   -- 397
      .assign "r" (.lit 1),   -- 398
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 399
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 400
      .br (.ne (.var "sn") (.var "ov")) 405,   -- 401
      .assign "ov" (.var "sn"),   -- 402
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 403
      .jmp 401,   -- 404
      .br (.eq (.var "ov") (.lit 1)) 408,   -- 405
      .prim "vnode_release(dir)",   -- 406
      .jmp 408,   -- 407
      .br (.ne (.var "r") (.lit 0)) 411,   -- 408
      .jmp 431,   -- 409
      .jmp 411,   -- 410
      .choose "m" (.lit 3),   -- 411
      .br (.ne (.var "m") (.sym "NULL" 0)) 431,   -- 412
      .choose "x" (.lit 4),   -- 413
      .br (.ne (.var "x") (.sym "NULL" 0)) 417,   -- 414
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 415
      .jmp 417,   -- 416
      .assign "c" (.var "x"),   -- 417
      .br (.ne (.var "c") (.sym "NULL" 0)) 430,   -- 418
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 419
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 420
      .br (.ne (.var "sn") (.var "ov")) 425,   -- 421
      .assign "ov" (.var "sn"),   -- 422
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 423
      .jmp 421,   -- 424
      .br (.eq (.var "ov") (.lit 1)) 428,   -- 425
      .prim "vnode_release(w)",   -- 426
      .jmp 428,   -- 427
      .assign "w" (.var "c"),   -- 428
      .jmp 430,   -- 429
      .jmp 431,   -- 430
      .br (.ne (.var "r") (.lit 0)) 443,   -- 431
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 432
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 433
      .br (.ne (.var "sn") (.var "ov")) 438,   -- 434
      .assign "ov" (.var "sn"),   -- 435
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 436
      .jmp 434,   -- 437
      .br (.eq (.var "ov") (.lit 1)) 441,   -- 438
      .prim "vnode_release(cur)",   -- 439
      .jmp 441,   -- 440
      .jmp 497,   -- 441
      .jmp 443,   -- 442
      .choose "fol" (.lit 2),   -- 443
      .br (.ne (.var "fol") (.lit 0)) 486,   -- 444
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 445
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 468,   -- 446
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 447
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 448
      .br (.ne (.var "sn") (.var "ov")) 453,   -- 449
      .assign "ov" (.var "sn"),   -- 450
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 451
      .jmp 449,   -- 452
      .br (.eq (.var "ov") (.lit 1)) 456,   -- 453
      .prim "vnode_release(w)",   -- 454
      .jmp 456,   -- 455
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 456
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 457
      .br (.ne (.var "sn") (.var "ov")) 462,   -- 458
      .assign "ov" (.var "sn"),   -- 459
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 460
      .jmp 458,   -- 461
      .br (.eq (.var "ov") (.lit 1)) 465,   -- 462
      .prim "vnode_release(cur)",   -- 463
      .jmp 465,   -- 464
      .assign "r" (.sym "ERR(ELOOP)" 1),   -- 465
      .jmp 497,   -- 466
      .jmp 468,   -- 467
      .br (.lt (.lit 3) (.var "w")) 470,   -- 468
      .jmp 468,   -- 469
      .assign "stk" (.add (.mul (.var "stk") (.lit 4)) (.var "w")),   -- 470
      .choose "wk" (.lit 2),   -- 471
      .br (.ne (.var "wk") (.lit 0)) 485,   -- 472
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 473
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 474
      .br (.ne (.var "sn") (.var "ov")) 479,   -- 475
      .assign "ov" (.var "sn"),   -- 476
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 477
      .jmp 475,   -- 478
      .br (.eq (.var "ov") (.lit 1)) 482,   -- 479
      .prim "vnode_release(cur)",   -- 480
      .jmp 482,   -- 481
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 482
      .assign "cur" (.var "root"),   -- 483
      .jmp 485,   -- 484
      .jmp 496,   -- 485
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 486
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 487
      .br (.ne (.var "sn") (.var "ov")) 492,   -- 488
      .assign "ov" (.var "sn"),   -- 489
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 490
      .jmp 488,   -- 491
      .br (.eq (.var "ov") (.lit 1)) 495,   -- 492
      .prim "vnode_release(cur)",   -- 493
      .jmp 495,   -- 494
      .assign "cur" (.var "w"),   -- 495
      .jmp 283,   -- 496
      .br .tt 518,   -- 497
      .choose "lnk" (.lit 4),   -- 498
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 499
      .br (.or (.ne (.add (.mul (.var "sq") (.lit 4)) (.var "lnk")) (.var "stk")) (.and (.eq (.var "lnk") (.lit 0)) (.ne (.var "stk") (.lit 0)))) 504,   -- 500
      .choose "lnk" (.lit 4),   -- 501
      .choose "sq" (.add (.var "stk") (.lit 1)),   -- 502
      .jmp 500,   -- 503
      .assign "stk" (.var "sq"),   -- 504
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 508,   -- 505
      .jmp 518,   -- 506
      .jmp 508,   -- 507
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 508
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 509
      .br (.ne (.var "sn") (.var "ov")) 514,   -- 510
      .assign "ov" (.var "sn"),   -- 511
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 512
      .jmp 510,   -- 513
      .br (.eq (.var "ov") (.lit 1)) 517,   -- 514
      .prim "vnode_release(lnk)",   -- 515
      .jmp 517,   -- 516
      .jmp 497,   -- 517
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 518
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 519
      .br (.ne (.var "sn") (.var "ov")) 524,   -- 520
      .assign "ov" (.var "sn"),   -- 521
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 522
      .jmp 520,   -- 523
      .br (.eq (.var "ov") (.lit 1)) 527,   -- 524
      .prim "vnode_release(root)",   -- 525
      .jmp 527,   -- 526
      .jmp 529,   -- 527
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 528
      .br (.ne (.var "ls") (.sym "NULL" 0)) 542,   -- 529
      .assign "v" (.var "hv"),   -- 530
      .assign "hv" (.lit 0),   -- 531
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 532
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 533
      .br (.ne (.var "sn") (.var "ov")) 538,   -- 534
      .assign "ov" (.var "sn"),   -- 535
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 536
      .jmp 534,   -- 537
      .br (.eq (.var "ov") (.lit 1)) 541,   -- 538
      .prim "vnode_release(v)",   -- 539
      .jmp 541,   -- 540
      .jmp 542,   -- 541
      .br (.eq (.var "r") (.lit 0)) 545,   -- 542
      .assign "hv" (.var "w"),   -- 543
      .jmp 545,   -- 544
      .jmp 702,   -- 545
      .br (.ne (.var "hv") (.lit 0)) 702,   -- 546
      .assign "v" (.var "hv"),   -- 547
      .choose "root" (.lit 4),   -- 548
      .br (.ne (.var "root") (.lit 0)) 552,   -- 549
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 550
      .jmp 552,   -- 551
      .br (.ne (.var "root") (.sym "NULL" 0)) 700,   -- 552
      .assign "cur" (.var "v"),   -- 553
      .fetchAdd "_" (Ref.at "vcnt" (.var "cur")) (.lit 1),   -- 554
      .assign "r" (.lit 0),   -- 555
      .br (.ne (.var "cur") (.var "root")) 681,   -- 556
      .assign "dir" (.var "cur"),   -- 557
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 558
      .choose "sk" (.lit 4),   -- 559
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 573,   -- 560
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 561
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 562
      .br (.ne (.var "sn") (.var "ov")) 567,   -- 563
      .assign "ov" (.var "sn"),   -- 564
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 565
      .jmp 563,   -- 566
      .br (.eq (.var "ov") (.lit 1)) 570,   -- 567
      .prim "vnode_release(dir)",   -- 568
      .jmp 570,   -- 569
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 570
      .jmp 640,   -- 571
      .jmp 573,   -- 572
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 578,   -- 573
      .assign "w" (.var "dir"),   -- 574
      .assign "r" (.lit 0),   -- 575
      .jmp 640,   -- 576
      .jmp 578,   -- 577
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 602,   -- 578
      .choose "m" (.lit 3),   -- 579
      .br (.ne (.var "m") (.sym "NULL" 0)) 601,   -- 580
      .choose "x" (.lit 4),   -- 581
      .br (.ne (.var "x") (.sym "NULL" 0)) 585,   -- 582
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 583
      .jmp 585,   -- 584
      .assign "c" (.var "x"),   -- 585
      .br (.ne (.var "c") (.sym "NULL" 0)) 599,   -- 586
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 587
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 588
      .br (.ne (.var "sn") (.var "ov")) 593,   -- 589
      .assign "ov" (.var "sn"),   -- 590
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 591
      .jmp 589,   -- 592
      .br (.eq (.var "ov") (.lit 1)) 596,   -- 593
      .prim "vnode_release(dir)",   -- 594
      .jmp 596,   -- 595
      .assign "dir" (.var "c"),   -- 596
      .choose "m" (.lit 3),   -- 597
      .jmp 600,   -- 598
      .assign "m" (.sym "NULL" 0),   -- 599
      .jmp 580,   -- 600
      .jmp 602,   -- 601
      .choose "w" (.lit 4),   -- 602
      .br (.ne (.var "w") (.lit 0)) 607,   -- 603
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 604
      .assign "r" (.lit 0),   -- 605
      .jmp 608,   -- 606
      .assign "r" (.lit 1),   -- 607
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 608
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 609
      .br (.ne (.var "sn") (.var "ov")) 614,   -- 610
      .assign "ov" (.var "sn"),   -- 611
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 612
      .jmp 610,   -- 613
      .br (.eq (.var "ov") (.lit 1)) 617,   -- 614
      .prim "vnode_release(dir)",   -- 615
      .jmp 617,   -- 616
      .br (.ne (.var "r") (.lit 0)) 620,   -- 617
      .jmp 640,   -- 618
      .jmp 620,   -- 619
      .choose "m" (.lit 3),   -- 620
      .br (.ne (.var "m") (.sym "NULL" 0)) 640,   -- 621
      .choose "x" (.lit 4),   -- 622
      .br (.ne (.var "x") (.sym "NULL" 0)) 626,   -- 623
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 624
      .jmp 626,   -- 625
      .assign "c" (.var "x"),   -- 626
      .br (.ne (.var "c") (.sym "NULL" 0)) 639,   -- 627
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 628
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 629
      .br (.ne (.var "sn") (.var "ov")) 634,   -- 630
      .assign "ov" (.var "sn"),   -- 631
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 632
      .jmp 630,   -- 633
      .br (.eq (.var "ov") (.lit 1)) 637,   -- 634
      .prim "vnode_release(w)",   -- 635
      .jmp 637,   -- 636
      .assign "w" (.var "c"),   -- 637
      .jmp 639,   -- 638
      .jmp 640,   -- 639
      .br (.ne (.var "r") (.lit 0)) 643,   -- 640
      .jmp 681,   -- 641
      .jmp 643,   -- 642
      .choose "r" (.lit 2),   -- 643
      .br (.ne (.var "r") (.lit 0)) 656,   -- 644
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 645
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 646
      .br (.ne (.var "sn") (.var "ov")) 651,   -- 647
      .assign "ov" (.var "sn"),   -- 648
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 649
      .jmp 647,   -- 650
      .br (.eq (.var "ov") (.lit 1)) 654,   -- 651
      .prim "vnode_release(w)",   -- 652
      .jmp 654,   -- 653
      .jmp 681,   -- 654
      .jmp 656,   -- 655
      .choose "nd" (.lit 2),   -- 656
      .br (.ne (.var "nd") (.lit 0)) 670,   -- 657
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 658
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 659
      .br (.ne (.var "sn") (.var "ov")) 664,   -- 660
      .assign "ov" (.var "sn"),   -- 661
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 662
      .jmp 660,   -- 663
      .br (.eq (.var "ov") (.lit 1)) 667,   -- 664
      .prim "vnode_release(w)",   -- 665
      .jmp 667,   -- 666
      .assign "r" (.sym "ERR(ERANGE)" 1),   -- 667
      .jmp 681,   -- 668
      .jmp 670,   -- 669
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 670
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 671
      .br (.ne (.var "sn") (.var "ov")) 676,   -- 672
      .assign "ov" (.var "sn"),   -- 673
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 674
      .jmp 672,   -- 675
      .br (.eq (.var "ov") (.lit 1)) 679,   -- 676
      .prim "vnode_release(cur)",   -- 677
      .jmp 679,   -- 678
      .assign "cur" (.var "w"),   -- 679
      .jmp 556,   -- 680
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 681
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 682
      .br (.ne (.var "sn") (.var "ov")) 687,   -- 683
      .assign "ov" (.var "sn"),   -- 684
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 685
      .jmp 683,   -- 686
      .br (.eq (.var "ov") (.lit 1)) 690,   -- 687
      .prim "vnode_release(cur)",   -- 688
      .jmp 690,   -- 689
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 690
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 691
      .br (.ne (.var "sn") (.var "ov")) 696,   -- 692
      .assign "ov" (.var "sn"),   -- 693
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 694
      .jmp 692,   -- 695
      .br (.eq (.var "ov") (.lit 1)) 699,   -- 696
      .prim "vnode_release(root)",   -- 697
      .jmp 699,   -- 698
      .jmp 701,   -- 699
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 700
      .jmp 702,   -- 701
      .jmp 907,   -- 702
      .choose "op" (.lit 11),   -- 703
      .br (.eq (.var "op") (.lit 0)) 726,   -- 704
      .br (.and (.eq (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 725,   -- 705
      .assign "root" (.var "hv"),   -- 706
      .choose "nt" (.lit 4),   -- 707
      .br (.ne (.var "nt") (.lit 0)) 715,   -- 708
      .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 709
      .br (.eq (.var "ok") (.lit 0)) 713,   -- 710
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 711
      .jmp 714,   -- 712
      .assign "nt" (.lit 0),   -- 713
      .jmp 715,   -- 714
      .br (.eq (.var "nt") (.sym "NULL" 0)) 718,   -- 715
      .jmp 723,   -- 716
      .jmp 718,   -- 717
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 718
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "root"),   -- 719
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 720
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "root"),   -- 721
      .store (Ref.at "umask" (.var "nt")) (.sym "022" 18),   -- 722
      .assign "tab" (.var "nt"),   -- 723
      .jmp 725,   -- 724
      .jmp 862,   -- 725
      .br (.eq (.var "op") (.lit 1)) 766,   -- 726
      .br (.ne (.var "tab") (.lit 0)) 765,   -- 727
      .assign "src" (.var "tab"),   -- 728
      .choose "nt" (.lit 4),   -- 729
      .br (.ne (.var "nt") (.lit 0)) 737,   -- 730
      .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 731
      .br (.eq (.var "ok") (.lit 0)) 735,   -- 732
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 733
      .jmp 736,   -- 734
      .assign "nt" (.lit 0),   -- 735
      .jmp 737,   -- 736
      .br (.eq (.var "nt") (.sym "NULL" 0)) 740,   -- 737
      .jmp 758,   -- 738
      .jmp 740,   -- 739
      .assign "l" (.var "src"),   -- 740
      .assign "me" .cpu,   -- 741
      .load "self" (Ref.at "current" (.var "me")),   -- 742
      .br .tt 749,   -- 743
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 744
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 748,   -- 745
      .jmp 749,   -- 746
      .jmp 748,   -- 747
      .jmp 743,   -- 748
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 0))),   -- 749
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 750
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "f"),   -- 751
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 1))),   -- 752
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 753
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "f"),   -- 754
      .load "e" (Ref.at "umask" (.var "src")),   -- 755
      .store (Ref.at "umask" (.var "nt")) (.var "e"),   -- 756
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 757
      .br (.ne (.var "nt") (.lit 0)) 764,   -- 758
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 759
      .br (.ne (.var "bx") (.lit 0)) 763,   -- 760
      .assign "pt" (.var "nt"),   -- 761
      .jmp 763,   -- 762
      .jmp 764,   -- 763
      .jmp 765,   -- 764
      .jmp 862,   -- 765
      .br (.eq (.var "op") (.lit 2)) 776,   -- 766
      .br (.ne (.var "tab") (.lit 0)) 775,   -- 767
      .assign "fc" (.var "tab"),   -- 768
      .fetchAdd "_" (Ref.at "refs" (.var "fc")) (.lit 1),   -- 769
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 770
      .br (.ne (.var "bx") (.lit 0)) 774,   -- 771
      .assign "pt" (.var "tab"),   -- 772
      .jmp 774,   -- 773
      .jmp 775,   -- 774
      .jmp 862,   -- 775
      .br (.eq (.var "op") (.lit 3)) 781,   -- 776
      .br (.eq (.var "tab") (.lit 0)) 780,   -- 777
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 778
      .jmp 780,   -- 779
      .jmp 862,   -- 780
      .br (.eq (.var "op") (.lit 4)) 787,   -- 781
      .br (.ne (.var "tab") (.lit 0)) 786,   -- 782
      .assign "pt" (.var "tab"),   -- 783
      .assign "tab" (.lit 0),   -- 784
      .jmp 786,   -- 785
      .jmp 862,   -- 786
      .br (.eq (.var "op") (.lit 5)) 797,   -- 787
      .br (.eq (.var "hv") (.lit 0)) 796,   -- 788
      .choose "mv" (.lit 3),   -- 789
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 790
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 791
      .br (.eq (.var "ok") (.lit 0)) 795,   -- 792
      .assign "hv" (.var "mv"),   -- 793
      .jmp 795,   -- 794
      .jmp 796,   -- 795
      .jmp 862,   -- 796
      .br (.eq (.var "op") (.lit 6)) 815,   -- 797
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 814,   -- 798
      .assign "fc" (.var "tab"),   -- 799
      .assign "l" (.var "fc"),   -- 800
      .assign "me" .cpu,   -- 801
      .load "self" (Ref.at "current" (.var "me")),   -- 802
      .br .tt 809,   -- 803
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 804
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 808,   -- 805
      .jmp 809,   -- 806
      .jmp 808,   -- 807
      .jmp 803,   -- 808
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 809
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 810
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 811
      .assign "hv" (.var "f"),   -- 812
      .jmp 814,   -- 813
      .jmp 862,   -- 814
      .br (.eq (.var "op") (.lit 7)) 833,   -- 815
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 832,   -- 816
      .assign "fc" (.var "tab"),   -- 817
      .assign "l" (.var "fc"),   -- 818
      .assign "me" .cpu,   -- 819
      .load "self" (Ref.at "current" (.var "me")),   -- 820
      .br .tt 827,   -- 821
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 822
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 826,   -- 823
      .jmp 827,   -- 824
      .jmp 826,   -- 825
      .jmp 821,   -- 826
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 827
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 828
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 829
      .assign "hv" (.var "f"),   -- 830
      .jmp 832,   -- 831
      .jmp 862,   -- 832
      .br (.lt (.var "op") (.lit 10)) 858,   -- 833
      .br (.and (.ne (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 857,   -- 834
      .assign "fc" (.var "tab"),   -- 835
      .assign "nv" (.var "hv"),   -- 836
      .assign "l" (.var "fc"),   -- 837
      .assign "me" .cpu,   -- 838
      .load "self" (Ref.at "current" (.var "me")),   -- 839
      .br .tt 846,   -- 840
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 841
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 845,   -- 842
      .jmp 846,   -- 843
      .jmp 845,   -- 844
      .jmp 840,   -- 845
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.sub (.var "op") (.lit 8)))),   -- 846
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.sub (.var "op") (.lit 8)))) (.var "nv"),   -- 847
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 848
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 849
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 850
      .br (.ne (.var "sn") (.var "ov")) 855,   -- 851
      .assign "ov" (.var "sn"),   -- 852
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 853
      .jmp 851,   -- 854
      .assign "hv" (.lit 0),   -- 855
      .jmp 857,   -- 856
      .jmp 862,   -- 857
      .br (.ne (.var "hv") (.lit 0)) 862,   -- 858
      .assign "pv" (.var "hv"),   -- 859
      .assign "hv" (.lit 0),   -- 860
      .jmp 862,   -- 861
      .br (.ne (.var "pt") (.lit 0)) 892,   -- 862
      .assign "fc" (.var "pt"),   -- 863
      .load "ov" (Ref.at "refs" (.var "fc")),   -- 864
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 865
      .br (.ne (.var "sn") (.var "ov")) 870,   -- 866
      .assign "ov" (.var "sn"),   -- 867
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 868
      .jmp 866,   -- 869
      .br (.ne (.var "ov") (.lit 1)) 873,   -- 870
      .jmp 890,   -- 871
      .jmp 873,   -- 872
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 873
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))) (.sym "NULL" 0),   -- 874
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 875
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 876
      .br (.ne (.var "sn") (.var "ov")) 881,   -- 877
      .assign "ov" (.var "sn"),   -- 878
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 879
      .jmp 877,   -- 880
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 881
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.sym "NULL" 0),   -- 882
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 883
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 884
      .br (.ne (.var "sn") (.var "ov")) 889,   -- 885
      .assign "ov" (.var "sn"),   -- 886
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 887
      .jmp 885,   -- 888
      .xchg "_" (Ref.at "clive" (.var "fc")) (.lit 0),   -- 889
      .assign "pt" (.lit 0),   -- 890
      .jmp 892,   -- 891
      .br (.ne (.var "pv") (.lit 0)) 902,   -- 892
      .assign "f" (.var "pv"),   -- 893
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 894
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 895
      .br (.ne (.var "sn") (.var "ov")) 900,   -- 896
      .assign "ov" (.var "sn"),   -- 897
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 898
      .jmp 896,   -- 899
      .assign "pv" (.lit 0),   -- 900
      .jmp 902,   -- 901
      .choose "mask" (.lit 513),   -- 902
      .br (.and (.ne (.var "tab") (.lit 0)) (.lt (.var "mask") (.lit 512))) 907,   -- 903
      .assign "fc" (.var "tab"),   -- 904
      .xchg "e" (Ref.at "umask" (.var "fc")) (.var "mask"),   -- 905
      .jmp 907,   -- 906
      .jmp 2   -- 907
    ]

set_option maxRecDepth 32000 in
theorem progA_eq : progA = progL := by
  decide

/-! ## The two programs inside it

Every instruction of vnode.lean's round is in the joined program five
higher, and every one of fscontext.lean's seven hundred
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
  (ins.succs q).all (fun t => decide (1 ≤ t) && decide (t ≤ 697)) &&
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
    (decide (3 ≤ q) && decide (3 ≤ t) && decide (t ≤ 207))) &&
  (wordOf ins != some "vcnt" || ins == cntGet "root" || ins == cntGet "f" ||
    (ins == cntLoad && (q == 149 || q == 175 || q == 183 || q == 194)) ||
    (ins == cntCas && (q == 150 || q == 153 || q == 176 || q == 179 || q == 184 || q == 187 ||
      q == 195 || q == 198)) ||
    (ins == cntMake && q == 91))

def vAlignedB : Bool :=
  (List.range 696).all fun i =>
    match Vn.progL[i + 1]? with
    | some ins => progL[i + 6]? == some (shiftI 5 ins) && vOK (i + 1) ins
    | none => false

def fAlignedB : Bool :=
  (List.range 204).all fun i =>
    match Fsc.progAL[i + 3]? with
    | some ins => progL[i + 703]? == some (shiftI 700 ins) && fOK (i + 3) ins
    | none => false

set_option maxRecDepth 100000 in
theorem vAligned : vAlignedB = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem fAligned : fAlignedB = true := by decide +kernel

/-- vnode's instruction under the joined pc `p` of its round. -/
theorem v_at {p : Nat} (h1 : 6 ≤ p) (h2 : p ≤ 701) :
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
theorem f_at {p : Nat} (h1 : 703 ≤ p) (h2 : p ≤ 906) :
    ∃ ins, Fsc.progA[p - 700]? = some ins ∧ progA[p]? = some (shiftI 700 ins) ∧ fOK (p - 700) ins = true := by
  have h := fAligned
  simp only [fAlignedB, List.all_eq_true, List.mem_range] at h
  have hi := h (p - 703) (by omega)
  have e1 : p - 703 + 3 = p - 700 := by omega
  have e2 : p - 703 + 703 = p := by omega
  rw [e1, e2] at hi
  rw [Fsc.progA_eq, progA_eq]
  rcases hv : Fsc.progAL[p - 700]? with _ | ins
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
fscontext's). The loop's own pcs (2 to 5 and 907) are neither. -/
def inV (p : Nat) : Prop := 6 ≤ p ∧ p ≤ 702
def inF (p : Nat) : Prop := p ≤ 1 ∨ (703 ≤ p ∧ p ≤ 906)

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
  if c.pc ≤ 1 then c else if 703 ≤ c.pc ∧ c.pc ≤ 906 then { c with pc := c.pc - 700 }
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
  pcB : ∀ c, (s.cpu c).pc ≤ 907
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
