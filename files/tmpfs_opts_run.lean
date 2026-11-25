-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_opts
import files.path_run

/-!
# files/tmpfs_opts_run.lean

The theorems of files/tmpfs_opts.lean's `tmpfs_opts_parse`, of one
CPU running it alone from its first instruction (files/path_run.lean's
`run`: the instructions of model/Sem.lean one after another, the
addresses of the string's bytes loaded kept as a trace), in the form
of files/fuse_opts_run.lean's. The program writes nothing another CPU
reads and reads nothing another CPU writes but the string, which is
the calling thread's own (its scratch area: files/mountcall.c) or a
constant (the boot's empty one), so alone is how it runs.

* `opts_inside`: every byte read is at `s + i` with `i < len`: none
  before the string, none at or past `s + len`. So the string needs
  no NUL, and a length that is the string's own keeps every read
  inside the buffer the caller named.
* `opts_ends`: the run is over (the pc past the last instruction)
  within `(len + 2) * optsW + optsC` instructions: the loop takes at
  most `optsW` (762) a byte and one more round for TMPFS_END past the
  end, the rest `optsC` (77). With the dispatcher's bound on the
  string (SCRATCH_LEN, 512 bytes with its NUL) that is a constant.

How. The listing (`prog_eq`) has one loop: its test at `loopH` (62),
the byte read at 64 only while `i < len` (63's test), `i` counted
up at `loopJ` (822) and the jump back at 823; before it, assignments
only, the last `i = 0` (61); after it, the stores of the results
(824 to 837). `table`, decided in one pass down the listing
(`okAll`, then `okAll_get` to each pc), says of each
instruction what the argument needs: only those five kinds of
instruction; none but 61 and 822 writes `i`, and none writes `s` or
`len`; none but 64 reads a byte; every branch and jump other than
the loop's two goes forward and stays in its part. From it
(`step_good`), at every step: `Inv` (`i ≤ len + 1` in the loop, `i ≤
len` inside its body, `i < len` at the read) holds, the trace grows
by at most the byte at `s + i`, and `mu`, the instructions left by
the count above, goes down.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.TmpfsOpts
open Model Files.Path

def prog : List Instr := compile parseS 0

set_option maxRecDepth 16000 in
def progL : List Instr :=
    [
      .assign "err" (.lit 0),   -- 0
      .assign "bk" (.lit 0),   -- 1
      .assign "bv" (.lit 0),   -- 2
      .assign "ino" (.lit 0),   -- 3
      .assign "ino_set" (.lit 0),   -- 4
      .assign "mode" (.lit 0),   -- 5
      .assign "mode_set" (.lit 0),   -- 6
      .assign "uid" (.lit 0),   -- 7
      .assign "uid_set" (.lit 0),   -- 8
      .assign "gid" (.lit 0),   -- 9
      .assign "gid_set" (.lit 0),   -- 10
      .assign "sbro" (.lit 0),   -- 11
      .assign "sbsync" (.lit 0),   -- 12
      .assign "sbmand" (.lit 0),   -- 13
      .assign "nsrc" (.var "src0"),   -- 14
      .assign "b" (.lit 0),   -- 15
      .assign "d" (.lit 0),   -- 16
      .assign "go" (.lit 0),   -- 17
      .assign "ok" (.lit 0),   -- 18
      .assign "sh" (.lit 0),   -- 19
      .assign "cm" (.lit 0),   -- 20
      .assign "e" (.lit 0),   -- 21
      .assign "g" (.lit 0),   -- 22
      .assign "st" (.lit 0),   -- 23
      .assign "klen" (.lit 0),   -- 24
      .assign "m0" (.lit 1),   -- 25
      .assign "m1" (.lit 1),   -- 26
      .assign "m2" (.lit 1),   -- 27
      .assign "m3" (.lit 1),   -- 28
      .assign "m4" (.lit 1),   -- 29
      .assign "m5" (.lit 1),   -- 30
      .assign "m6" (.lit 1),   -- 31
      .assign "m7" (.lit 1),   -- 32
      .assign "m8" (.lit 1),   -- 33
      .assign "m9" (.lit 1),   -- 34
      .assign "m10" (.lit 1),   -- 35
      .assign "m11" (.lit 1),   -- 36
      .assign "m12" (.lit 1),   -- 37
      .assign "m13" (.lit 1),   -- 38
      .assign "m14" (.lit 1),   -- 39
      .assign "m15" (.lit 1),   -- 40
      .assign "m16" (.lit 1),   -- 41
      .assign "m17" (.lit 1),   -- 42
      .assign "m18" (.lit 1),   -- 43
      .assign "m19" (.lit 1),   -- 44
      .assign "h0" (.lit 1),   -- 45
      .assign "h1" (.lit 1),   -- 46
      .assign "h2" (.lit 1),   -- 47
      .assign "h3" (.lit 1),   -- 48
      .assign "kid" (.lit 99),   -- 49
      .assign "vph" (.lit 0),   -- 50
      .assign "base" (.lit 0),   -- 51
      .assign "val" (.lit 0),   -- 52
      .assign "nd" (.lit 0),   -- 53
      .assign "vbad" (.lit 0),   -- 54
      .assign "vlen" (.lit 0),   -- 55
      .assign "mph" (.lit 0),   -- 56
      .assign "mb" (.lit 10),   -- 57
      .assign "mval" (.lit 0),   -- 58
      .assign "mpct" (.lit 0),   -- 59
      .assign "mbad" (.lit 0),   -- 60
      .assign "i" (.lit 0),   -- 61
      .br (.and (.lt (.var "i") (.add (.var "len") (.lit 1))) (.eq (.var "err") (.lit 0))) 824,   -- 62
      .br (.lt (.var "i") (.var "len")) 66,   -- 63
      .load "b" (Ref.at "pbyte" (.add (.var "s") (.var "i"))),   -- 64
      .jmp 67,   -- 65
      .assign "b" (.sym "TMPFS_END" 256),   -- 66
      .assign "e" (.lit 0),   -- 67
      .assign "g" (.lit 0),   -- 68
      .br (.eq (.var "cm") (.lit 1)) 75,   -- 69
      .br (.and (.lt (.lit 47) (.var "b")) (.lt (.var "b") (.lit 58))) 73,   -- 70
      .assign "g" (.lit 1),   -- 71
      .jmp 74,   -- 72
      .assign "e" (.lit 1),   -- 73
      .jmp 75,   -- 74
      .br (.eq (.var "b") (.sym "TMPFS_END" 256)) 78,   -- 75
      .assign "e" (.lit 1),   -- 76
      .jmp 78,   -- 77
      .assign "cm" (.lit 0),   -- 78
      .br (.eq (.var "g") (.lit 1)) 111,   -- 79
      .br (.eq (.var "st") (.lit 0)) 103,   -- 80
      .assign "m0" (.lit 0),   -- 81
      .assign "m1" (.lit 0),   -- 82
      .assign "m2" (.lit 0),   -- 83
      .assign "m3" (.lit 0),   -- 84
      .assign "m4" (.lit 0),   -- 85
      .assign "m5" (.lit 0),   -- 86
      .assign "m6" (.lit 0),   -- 87
      .assign "m7" (.lit 0),   -- 88
      .assign "m8" (.lit 0),   -- 89
      .assign "m9" (.lit 0),   -- 90
      .assign "m10" (.lit 0),   -- 91
      .assign "m11" (.lit 0),   -- 92
      .assign "m12" (.lit 0),   -- 93
      .assign "m13" (.lit 0),   -- 94
      .assign "m14" (.lit 0),   -- 95
      .assign "m15" (.lit 0),   -- 96
      .assign "m16" (.lit 0),   -- 97
      .assign "m17" (.lit 0),   -- 98
      .assign "m18" (.lit 0),   -- 99
      .assign "m19" (.lit 0),   -- 100
      .assign "klen" (.add (.var "klen") (.lit 1)),   -- 101
      .jmp 110,   -- 102
      .assign "h0" (.lit 0),   -- 103
      .assign "h1" (.lit 0),   -- 104
      .assign "h2" (.lit 0),   -- 105
      .assign "h3" (.lit 0),   -- 106
      .assign "vbad" (.lit 1),   -- 107
      .assign "mbad" (.lit 1),   -- 108
      .assign "vlen" (.add (.var "vlen") (.lit 1)),   -- 109
      .jmp 111,   -- 110
      .br (.eq (.var "e") (.lit 1)) 322,   -- 111
      .br (.and (.eq (.var "klen") (.lit 0)) (.eq (.var "st") (.lit 0))) 114,   -- 112
      .jmp 283,   -- 113
      .br (.eq (.var "st") (.lit 0)) 177,   -- 114
      .br (.and (.eq (.var "m0") (.lit 1)) (.eq (.var "klen") (.lit 4))) 118,   -- 115
      .assign "kid" (.lit 0),   -- 116
      .jmp 176,   -- 117
      .br (.and (.eq (.var "m1") (.lit 1)) (.eq (.var "klen") (.lit 9))) 121,   -- 118
      .assign "kid" (.lit 1),   -- 119
      .jmp 176,   -- 120
      .br (.and (.eq (.var "m2") (.lit 1)) (.eq (.var "klen") (.lit 9))) 124,   -- 121
      .assign "kid" (.lit 2),   -- 122
      .jmp 176,   -- 123
      .br (.and (.eq (.var "m3") (.lit 1)) (.eq (.var "klen") (.lit 4))) 127,   -- 124
      .assign "kid" (.lit 3),   -- 125
      .jmp 176,   -- 126
      .br (.and (.eq (.var "m4") (.lit 1)) (.eq (.var "klen") (.lit 3))) 130,   -- 127
      .assign "kid" (.lit 4),   -- 128
      .jmp 176,   -- 129
      .br (.and (.eq (.var "m5") (.lit 1)) (.eq (.var "klen") (.lit 3))) 133,   -- 130
      .assign "kid" (.lit 5),   -- 131
      .jmp 176,   -- 132
      .br (.and (.eq (.var "m6") (.lit 1)) (.eq (.var "klen") (.lit 4))) 136,   -- 133
      .assign "kid" (.lit 6),   -- 134
      .jmp 176,   -- 135
      .br (.and (.eq (.var "m7") (.lit 1)) (.eq (.var "klen") (.lit 7))) 139,   -- 136
      .assign "kid" (.lit 7),   -- 137
      .jmp 176,   -- 138
      .br (.and (.eq (.var "m8") (.lit 1)) (.eq (.var "klen") (.lit 7))) 142,   -- 139
      .assign "kid" (.lit 8),   -- 140
      .jmp 176,   -- 141
      .br (.and (.eq (.var "m9") (.lit 1)) (.eq (.var "klen") (.lit 6))) 145,   -- 142
      .assign "kid" (.lit 9),   -- 143
      .jmp 176,   -- 144
      .br (.and (.eq (.var "m10") (.lit 1)) (.eq (.var "klen") (.lit 6))) 148,   -- 145
      .assign "kid" (.lit 10),   -- 146
      .jmp 176,   -- 147
      .br (.and (.eq (.var "m11") (.lit 1)) (.eq (.var "klen") (.lit 7))) 151,   -- 148
      .assign "kid" (.lit 11),   -- 149
      .jmp 176,   -- 150
      .br (.and (.eq (.var "m12") (.lit 1)) (.eq (.var "klen") (.lit 8))) 154,   -- 151
      .assign "kid" (.lit 12),   -- 152
      .jmp 176,   -- 153
      .br (.and (.eq (.var "m13") (.lit 1)) (.eq (.var "klen") (.lit 4))) 157,   -- 154
      .assign "kid" (.lit 13),   -- 155
      .jmp 176,   -- 156
      .br (.and (.eq (.var "m14") (.lit 1)) (.eq (.var "klen") (.lit 2))) 160,   -- 157
      .assign "kid" (.lit 14),   -- 158
      .jmp 176,   -- 159
      .br (.and (.eq (.var "m15") (.lit 1)) (.eq (.var "klen") (.lit 4))) 163,   -- 160
      .assign "kid" (.lit 15),   -- 161
      .jmp 176,   -- 162
      .br (.and (.eq (.var "m16") (.lit 1)) (.eq (.var "klen") (.lit 5))) 166,   -- 163
      .assign "kid" (.lit 16),   -- 164
      .jmp 176,   -- 165
      .br (.and (.eq (.var "m17") (.lit 1)) (.eq (.var "klen") (.lit 10))) 169,   -- 166
      .assign "kid" (.lit 17),   -- 167
      .jmp 176,   -- 168
      .br (.and (.eq (.var "m18") (.lit 1)) (.eq (.var "klen") (.lit 6))) 172,   -- 169
      .assign "kid" (.lit 18),   -- 170
      .jmp 176,   -- 171
      .br (.and (.eq (.var "m19") (.lit 1)) (.eq (.var "klen") (.lit 2))) 175,   -- 172
      .assign "kid" (.lit 19),   -- 173
      .jmp 176,   -- 174
      .assign "kid" (.lit 99),   -- 175
      .jmp 177,   -- 176
      .assign "ok" (.lit 0),   -- 177
      .br (.or (.eq (.var "vph") (.lit 2)) (.eq (.var "vph") (.lit 5))) 181,   -- 178
      .assign "ok" (.lit 1),   -- 179
      .jmp 181,   -- 180
      .br (.and (.eq (.var "vph") (.lit 3)) (.lt (.lit 0) (.var "nd"))) 184,   -- 181
      .assign "ok" (.lit 1),   -- 182
      .jmp 184,   -- 183
      .br (.eq (.var "vbad") (.lit 0)) 186,   -- 184
      .jmp 187,   -- 185
      .assign "ok" (.lit 0),   -- 186
      .br (.eq (.var "kid") (.lit 0)) 197,   -- 187
      .br (.and (.and (.eq (.var "st") (.lit 1)) (.and (.lt (.lit 0) (.var "vlen")) (.and (.eq (.var "mbad") (.lit 0)) (.ne (.var "mph") (.lit 2))))) (.or (.eq (.var "mpct") (.lit 0)) (.lt (.var "mval") (.add (.sym "TMPFS_PCT_MAX" 1048576) (.lit 1))))) 195,   -- 188
      .br (.eq (.var "mpct") (.lit 0)) 192,   -- 189
      .assign "bk" (.lit 1),   -- 190
      .jmp 193,   -- 191
      .assign "bk" (.lit 2),   -- 192
      .assign "bv" (.var "mval"),   -- 193
      .jmp 196,   -- 194
      .assign "err" (.lit 1),   -- 195
      .jmp 283,   -- 196
      .br (.eq (.var "kid") (.lit 1)) 204,   -- 197
      .br (.and (.and (.eq (.var "st") (.lit 1)) (.and (.lt (.lit 0) (.var "vlen")) (.and (.eq (.var "mbad") (.lit 0)) (.ne (.var "mph") (.lit 2))))) (.eq (.var "mpct") (.lit 0))) 202,   -- 198
      .assign "bk" (.lit 3),   -- 199
      .assign "bv" (.var "mval"),   -- 200
      .jmp 203,   -- 201
      .assign "err" (.lit 1),   -- 202
      .jmp 283,   -- 203
      .br (.eq (.var "kid") (.lit 2)) 211,   -- 204
      .br (.and (.and (.eq (.var "st") (.lit 1)) (.and (.lt (.lit 0) (.var "vlen")) (.and (.eq (.var "mbad") (.lit 0)) (.ne (.var "mph") (.lit 2))))) (.eq (.var "mpct") (.lit 0))) 209,   -- 205
      .assign "ino" (.var "mval"),   -- 206
      .assign "ino_set" (.lit 1),   -- 207
      .jmp 210,   -- 208
      .assign "err" (.lit 1),   -- 209
      .jmp 283,   -- 210
      .br (.eq (.var "kid") (.lit 3)) 218,   -- 211
      .br (.and (.eq (.var "st") (.lit 1)) (.eq (.var "ok") (.lit 1))) 216,   -- 212
      .assign "mode" (.mod (.var "val") (.lit 4096)),   -- 213
      .assign "mode_set" (.lit 1),   -- 214
      .jmp 217,   -- 215
      .assign "err" (.lit 1),   -- 216
      .jmp 283,   -- 217
      .br (.eq (.var "kid") (.lit 4)) 225,   -- 218
      .br (.and (.and (.eq (.var "st") (.lit 1)) (.eq (.var "ok") (.lit 1))) (.ne (.var "val") (.sym "UINT32_MAX" 4294967295))) 223,   -- 219
      .assign "uid" (.var "val"),   -- 220
      .assign "uid_set" (.lit 1),   -- 221
      .jmp 224,   -- 222
      .assign "err" (.lit 1),   -- 223
      .jmp 283,   -- 224
      .br (.eq (.var "kid") (.lit 5)) 232,   -- 225
      .br (.and (.and (.eq (.var "st") (.lit 1)) (.eq (.var "ok") (.lit 1))) (.ne (.var "val") (.sym "UINT32_MAX" 4294967295))) 230,   -- 226
      .assign "gid" (.var "val"),   -- 227
      .assign "gid_set" (.lit 1),   -- 228
      .jmp 231,   -- 229
      .assign "err" (.lit 1),   -- 230
      .jmp 283,   -- 231
      .br (.eq (.var "kid") (.lit 6)) 237,   -- 232
      .br (.and (.eq (.var "st") (.lit 1)) (.or (.or (.or (.and (.eq (.var "h0") (.lit 1)) (.eq (.var "vlen") (.lit 5))) (.and (.eq (.var "h1") (.lit 1)) (.eq (.var "vlen") (.lit 6)))) (.and (.eq (.var "h2") (.lit 1)) (.eq (.var "vlen") (.lit 11)))) (.and (.eq (.var "h3") (.lit 1)) (.eq (.var "vlen") (.lit 6))))) 235,   -- 233
      .jmp 236,   -- 234
      .assign "err" (.lit 1),   -- 235
      .jmp 283,   -- 236
      .br (.eq (.var "kid") (.lit 7)) 242,   -- 237
      .br (.eq (.var "st") (.lit 0)) 240,   -- 238
      .jmp 241,   -- 239
      .assign "err" (.lit 1),   -- 240
      .jmp 283,   -- 241
      .br (.eq (.var "kid") (.lit 8)) 247,   -- 242
      .br (.eq (.var "st") (.lit 0)) 245,   -- 243
      .jmp 246,   -- 244
      .assign "err" (.lit 1),   -- 245
      .jmp 283,   -- 246
      .br (.eq (.var "kid") (.lit 9)) 252,   -- 247
      .br (.eq (.var "st") (.lit 0)) 250,   -- 248
      .jmp 251,   -- 249
      .assign "err" (.lit 1),   -- 250
      .jmp 283,   -- 251
      .br (.eq (.var "kid") (.lit 10)) 258,   -- 252
      .br (.and (.eq (.var "st") (.lit 1)) (.and (.lt (.lit 0) (.var "vlen")) (.eq (.var "nsrc") (.lit 0)))) 256,   -- 253
      .assign "nsrc" (.lit 1),   -- 254
      .jmp 257,   -- 255
      .assign "err" (.lit 1),   -- 256
      .jmp 283,   -- 257
      .br (.eq (.var "kid") (.lit 11)) 260,   -- 258
      .jmp 283,   -- 259
      .br (.eq (.var "kid") (.lit 12)) 262,   -- 260
      .jmp 283,   -- 261
      .br (.eq (.var "kid") (.lit 13)) 265,   -- 262
      .assign "sbmand" (.lit 1),   -- 263
      .jmp 283,   -- 264
      .br (.eq (.var "kid") (.lit 14)) 268,   -- 265
      .assign "sbro" (.lit 1),   -- 266
      .jmp 283,   -- 267
      .br (.eq (.var "kid") (.lit 15)) 271,   -- 268
      .assign "sbsync" (.lit 1),   -- 269
      .jmp 283,   -- 270
      .br (.eq (.var "kid") (.lit 16)) 274,   -- 271
      .assign "sbsync" (.lit 2),   -- 272
      .jmp 283,   -- 273
      .br (.eq (.var "kid") (.lit 17)) 276,   -- 274
      .jmp 283,   -- 275
      .br (.eq (.var "kid") (.lit 18)) 279,   -- 276
      .assign "sbmand" (.lit 2),   -- 277
      .jmp 283,   -- 278
      .br (.eq (.var "kid") (.lit 19)) 282,   -- 279
      .assign "sbro" (.lit 2),   -- 280
      .jmp 283,   -- 281
      .assign "err" (.lit 1),   -- 282
      .assign "st" (.lit 0),   -- 283
      .assign "klen" (.lit 0),   -- 284
      .assign "m0" (.lit 1),   -- 285
      .assign "m1" (.lit 1),   -- 286
      .assign "m2" (.lit 1),   -- 287
      .assign "m3" (.lit 1),   -- 288
      .assign "m4" (.lit 1),   -- 289
      .assign "m5" (.lit 1),   -- 290
      .assign "m6" (.lit 1),   -- 291
      .assign "m7" (.lit 1),   -- 292
      .assign "m8" (.lit 1),   -- 293
      .assign "m9" (.lit 1),   -- 294
      .assign "m10" (.lit 1),   -- 295
      .assign "m11" (.lit 1),   -- 296
      .assign "m12" (.lit 1),   -- 297
      .assign "m13" (.lit 1),   -- 298
      .assign "m14" (.lit 1),   -- 299
      .assign "m15" (.lit 1),   -- 300
      .assign "m16" (.lit 1),   -- 301
      .assign "m17" (.lit 1),   -- 302
      .assign "m18" (.lit 1),   -- 303
      .assign "m19" (.lit 1),   -- 304
      .assign "h0" (.lit 1),   -- 305
      .assign "h1" (.lit 1),   -- 306
      .assign "h2" (.lit 1),   -- 307
      .assign "h3" (.lit 1),   -- 308
      .assign "kid" (.lit 99),   -- 309
      .assign "vph" (.lit 0),   -- 310
      .assign "base" (.lit 0),   -- 311
      .assign "val" (.lit 0),   -- 312
      .assign "nd" (.lit 0),   -- 313
      .assign "vbad" (.lit 0),   -- 314
      .assign "vlen" (.lit 0),   -- 315
      .assign "mph" (.lit 0),   -- 316
      .assign "mb" (.lit 10),   -- 317
      .assign "mval" (.lit 0),   -- 318
      .assign "mpct" (.lit 0),   -- 319
      .assign "mbad" (.lit 0),   -- 320
      .jmp 322,   -- 321
      .br (.eq (.var "b") (.sym "TMPFS_END" 256)) 324,   -- 322
      .jmp 822,   -- 323
      .br (.eq (.var "b") (.sym "','" 44)) 327,   -- 324
      .assign "cm" (.lit 1),   -- 325
      .jmp 822,   -- 326
      .br (.eq (.var "st") (.lit 0)) 454,   -- 327
      .br (.eq (.var "b") (.sym "'='" 61)) 392,   -- 328
      .br (.and (.eq (.var "m0") (.lit 1)) (.eq (.var "klen") (.lit 4))) 332,   -- 329
      .assign "kid" (.lit 0),   -- 330
      .jmp 390,   -- 331
      .br (.and (.eq (.var "m1") (.lit 1)) (.eq (.var "klen") (.lit 9))) 335,   -- 332
      .assign "kid" (.lit 1),   -- 333
      .jmp 390,   -- 334
      .br (.and (.eq (.var "m2") (.lit 1)) (.eq (.var "klen") (.lit 9))) 338,   -- 335
      .assign "kid" (.lit 2),   -- 336
      .jmp 390,   -- 337
      .br (.and (.eq (.var "m3") (.lit 1)) (.eq (.var "klen") (.lit 4))) 341,   -- 338
      .assign "kid" (.lit 3),   -- 339
      .jmp 390,   -- 340
      .br (.and (.eq (.var "m4") (.lit 1)) (.eq (.var "klen") (.lit 3))) 344,   -- 341
      .assign "kid" (.lit 4),   -- 342
      .jmp 390,   -- 343
      .br (.and (.eq (.var "m5") (.lit 1)) (.eq (.var "klen") (.lit 3))) 347,   -- 344
      .assign "kid" (.lit 5),   -- 345
      .jmp 390,   -- 346
      .br (.and (.eq (.var "m6") (.lit 1)) (.eq (.var "klen") (.lit 4))) 350,   -- 347
      .assign "kid" (.lit 6),   -- 348
      .jmp 390,   -- 349
      .br (.and (.eq (.var "m7") (.lit 1)) (.eq (.var "klen") (.lit 7))) 353,   -- 350
      .assign "kid" (.lit 7),   -- 351
      .jmp 390,   -- 352
      .br (.and (.eq (.var "m8") (.lit 1)) (.eq (.var "klen") (.lit 7))) 356,   -- 353
      .assign "kid" (.lit 8),   -- 354
      .jmp 390,   -- 355
      .br (.and (.eq (.var "m9") (.lit 1)) (.eq (.var "klen") (.lit 6))) 359,   -- 356
      .assign "kid" (.lit 9),   -- 357
      .jmp 390,   -- 358
      .br (.and (.eq (.var "m10") (.lit 1)) (.eq (.var "klen") (.lit 6))) 362,   -- 359
      .assign "kid" (.lit 10),   -- 360
      .jmp 390,   -- 361
      .br (.and (.eq (.var "m11") (.lit 1)) (.eq (.var "klen") (.lit 7))) 365,   -- 362
      .assign "kid" (.lit 11),   -- 363
      .jmp 390,   -- 364
      .br (.and (.eq (.var "m12") (.lit 1)) (.eq (.var "klen") (.lit 8))) 368,   -- 365
      .assign "kid" (.lit 12),   -- 366
      .jmp 390,   -- 367
      .br (.and (.eq (.var "m13") (.lit 1)) (.eq (.var "klen") (.lit 4))) 371,   -- 368
      .assign "kid" (.lit 13),   -- 369
      .jmp 390,   -- 370
      .br (.and (.eq (.var "m14") (.lit 1)) (.eq (.var "klen") (.lit 2))) 374,   -- 371
      .assign "kid" (.lit 14),   -- 372
      .jmp 390,   -- 373
      .br (.and (.eq (.var "m15") (.lit 1)) (.eq (.var "klen") (.lit 4))) 377,   -- 374
      .assign "kid" (.lit 15),   -- 375
      .jmp 390,   -- 376
      .br (.and (.eq (.var "m16") (.lit 1)) (.eq (.var "klen") (.lit 5))) 380,   -- 377
      .assign "kid" (.lit 16),   -- 378
      .jmp 390,   -- 379
      .br (.and (.eq (.var "m17") (.lit 1)) (.eq (.var "klen") (.lit 10))) 383,   -- 380
      .assign "kid" (.lit 17),   -- 381
      .jmp 390,   -- 382
      .br (.and (.eq (.var "m18") (.lit 1)) (.eq (.var "klen") (.lit 6))) 386,   -- 383
      .assign "kid" (.lit 18),   -- 384
      .jmp 390,   -- 385
      .br (.and (.eq (.var "m19") (.lit 1)) (.eq (.var "klen") (.lit 2))) 389,   -- 386
      .assign "kid" (.lit 19),   -- 387
      .jmp 390,   -- 388
      .assign "kid" (.lit 99),   -- 389
      .assign "st" (.lit 1),   -- 390
      .jmp 453,   -- 391
      .br (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 115)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 361))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 634))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 869))) 394,   -- 392
      .jmp 395,   -- 393
      .assign "m0" (.lit 0),   -- 394
      .br (.or (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 370))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 607))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 866))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1132))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1391))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1635))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1899))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2163))) 397,   -- 395
      .jmp 398,   -- 396
      .assign "m1" (.lit 0),   -- 397
      .br (.or (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 370))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 607))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 873))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1134))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1391))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1636))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1893))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2163))) 400,   -- 398
      .jmp 401,   -- 399
      .assign "m2" (.lit 0),   -- 400
      .br (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 109)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 612))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 869))) 403,   -- 401
      .jmp 404,   -- 402
      .assign "m3" (.lit 0),   -- 403
      .br (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 117)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 361))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 612))) 406,   -- 404
      .jmp 407,   -- 405
      .assign "m4" (.lit 0),   -- 406
      .br (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 103)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 361))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 612))) 409,   -- 407
      .jmp 410,   -- 408
      .assign "m5" (.lit 0),   -- 409
      .br (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 104)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 373))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 615))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 869))) 412,   -- 410
      .jmp 413,   -- 411
      .assign "m6" (.lit 0),   -- 412
      .br (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 105)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 366))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 623))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 868))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1125))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1331))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1586))) 415,   -- 413
      .jmp 416,   -- 414
      .assign "m7" (.lit 0),   -- 415
      .br (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 105)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 366))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 623))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 868))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1125))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1334))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1588))) 418,   -- 416
      .jmp 419,   -- 417
      .assign "m8" (.lit 0),   -- 418
      .br (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 627))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 887))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1121))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1392))) 421,   -- 419
      .jmp 422,   -- 420
      .assign "m9" (.lit 0),   -- 421
      .br (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 115)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 629))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 882))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1123))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1381))) 424,   -- 422
      .jmp 425,   -- 423
      .assign "m10" (.lit 0),   -- 424
      .br (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 100)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 361))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 626))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 883))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1145))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1390))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1635))) 427,   -- 425
      .jmp 428,   -- 426
      .assign "m11" (.lit 0),   -- 427
      .br (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 108)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 353))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 634))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 889))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1140))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1385))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1645))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1893))) 430,   -- 428
      .jmp 431,   -- 429
      .assign "m12" (.lit 0),   -- 430
      .br (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 109)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 353))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 622))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 868))) 433,   -- 431
      .jmp 434,   -- 432
      .assign "m13" (.lit 0),   -- 433
      .br (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 114)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) 436,   -- 434
      .jmp 437,   -- 435
      .assign "m14" (.lit 0),   -- 436
      .br (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 115)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 377))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 622))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 867))) 439,   -- 437
      .jmp 440,   -- 438
      .assign "m15" (.lit 0),   -- 439
      .br (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 97)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 371))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 633))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 878))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1123))) 442,   -- 440
      .jmp 443,   -- 441
      .assign "m16" (.lit 0),   -- 442
      .br (.or (.or (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 620))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 865))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1146))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1401))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1652))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1897))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2157))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2405))) 445,   -- 443
      .jmp 446,   -- 444
      .assign "m17" (.lit 0),   -- 445
      .br (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 621))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 865))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1134))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1380))) 448,   -- 446
      .jmp 449,   -- 447
      .assign "m18" (.lit 0),   -- 448
      .br (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 114)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 375))) 451,   -- 449
      .jmp 452,   -- 450
      .assign "m19" (.lit 0),   -- 451
      .assign "klen" (.add (.var "klen") (.lit 1)),   -- 452
      .jmp 822,   -- 453
      .assign "d" (.lit 99),   -- 454
      .br (.and (.lt (.lit 47) (.var "b")) (.lt (.var "b") (.lit 58))) 458,   -- 455
      .assign "d" (.sub (.var "b") (.lit 48)),   -- 456
      .jmp 458,   -- 457
      .br (.and (.lt (.lit 96) (.var "b")) (.lt (.var "b") (.lit 103))) 461,   -- 458
      .assign "d" (.sub (.var "b") (.lit 87)),   -- 459
      .jmp 461,   -- 460
      .br (.and (.lt (.lit 64) (.var "b")) (.lt (.var "b") (.lit 71))) 464,   -- 461
      .assign "d" (.sub (.var "b") (.lit 55)),   -- 462
      .jmp 464,   -- 463
      .br (.or (.or (.or (.or (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 357))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 630))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 869))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1138))) 466,   -- 464
      .jmp 467,   -- 465
      .assign "h0" (.lit 0),   -- 466
      .br (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 97)) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 364))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 631))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 865))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1145))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1395))) 469,   -- 467
      .jmp 470,   -- 468
      .assign "h1" (.lit 0),   -- 469
      .br (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 119)) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 361))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 628))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 872))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1129))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1390))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1631))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1907))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 2153))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 2426))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 2661))) 472,   -- 470
      .jmp 473,   -- 471
      .assign "h2" (.lit 0),   -- 472
      .br (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 97)) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 356))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 630))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 873))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1139))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1381))) 475,   -- 473
      .jmp 476,   -- 474
      .assign "h3" (.lit 0),   -- 475
      .br (.eq (.var "vbad") (.lit 0)) 532,   -- 476
      .assign "go" (.lit 1),   -- 477
      .br (.eq (.var "vph") (.lit 0)) 484,   -- 478
      .assign "vph" (.lit 1),   -- 479
      .br (.eq (.var "b") (.sym "'+'" 43)) 483,   -- 480
      .assign "go" (.lit 0),   -- 481
      .jmp 483,   -- 482
      .jmp 484,   -- 483
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 1))) 497,   -- 484
      .br (.eq (.var "kid") (.lit 3)) 489,   -- 485
      .assign "base" (.lit 8),   -- 486
      .assign "vph" (.lit 3),   -- 487
      .jmp 496,   -- 488
      .br (.eq (.var "b") (.sym "'0'" 48)) 494,   -- 489
      .assign "vph" (.lit 2),   -- 490
      .assign "nd" (.lit 1),   -- 491
      .assign "go" (.lit 0),   -- 492
      .jmp 496,   -- 493
      .assign "base" (.lit 10),   -- 494
      .assign "vph" (.lit 3),   -- 495
      .jmp 518,   -- 496
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 2))) 505,   -- 497
      .br (.or (.eq (.var "b") (.sym "'x'" 120)) (.eq (.var "b") (.sym "'X'" 88))) 502,   -- 498
      .assign "vph" (.lit 4),   -- 499
      .assign "go" (.lit 0),   -- 500
      .jmp 504,   -- 501
      .assign "base" (.lit 8),   -- 502
      .assign "vph" (.lit 3),   -- 503
      .jmp 518,   -- 504
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 4))) 514,   -- 505
      .br (.lt (.var "d") (.lit 16)) 511,   -- 506
      .assign "base" (.lit 16),   -- 507
      .assign "nd" (.lit 0),   -- 508
      .assign "vph" (.lit 3),   -- 509
      .jmp 513,   -- 510
      .assign "vbad" (.lit 1),   -- 511
      .assign "go" (.lit 0),   -- 512
      .jmp 518,   -- 513
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 5))) 518,   -- 514
      .assign "vbad" (.lit 1),   -- 515
      .assign "go" (.lit 0),   -- 516
      .jmp 518,   -- 517
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 3))) 531,   -- 518
      .br (.lt (.var "d") (.var "base")) 526,   -- 519
      .assign "val" (.add (.mul (.var "val") (.var "base")) (.var "d")),   -- 520
      .assign "nd" (.add (.var "nd") (.lit 1)),   -- 521
      .br (.lt (.sym "UINT32_MAX" 4294967295) (.var "val")) 525,   -- 522
      .assign "vbad" (.lit 1),   -- 523
      .jmp 525,   -- 524
      .jmp 530,   -- 525
      .br (.and (.eq (.var "b") (.sym "'\\n'" 10)) (.lt (.lit 0) (.var "nd"))) 529,   -- 526
      .assign "vph" (.lit 5),   -- 527
      .jmp 530,   -- 528
      .assign "vbad" (.lit 1),   -- 529
      .jmp 531,   -- 530
      .jmp 532,   -- 531
      .br (.eq (.var "mbad") (.lit 0)) 821,   -- 532
      .br (.eq (.var "mph") (.lit 0)) 625,   -- 533
      .br (.eq (.var "b") (.sym "'0'" 48)) 538,   -- 534
      .assign "mph" (.lit 1),   -- 535
      .assign "mb" (.lit 8),   -- 536
      .jmp 624,   -- 537
      .br (.lt (.var "d") (.lit 10)) 543,   -- 538
      .assign "mb" (.lit 10),   -- 539
      .assign "mval" (.var "d"),   -- 540
      .assign "mph" (.lit 3),   -- 541
      .jmp 624,   -- 542
      .assign "sh" (.lit 0),   -- 543
      .br (.eq (.var "b") (.sym "'K'" 75)) 547,   -- 544
      .assign "sh" (.lit 1),   -- 545
      .jmp 547,   -- 546
      .br (.eq (.var "b") (.sym "'M'" 77)) 550,   -- 547
      .assign "sh" (.lit 2),   -- 548
      .jmp 550,   -- 549
      .br (.eq (.var "b") (.sym "'G'" 71)) 553,   -- 550
      .assign "sh" (.lit 3),   -- 551
      .jmp 553,   -- 552
      .br (.eq (.var "b") (.sym "'T'" 84)) 556,   -- 553
      .assign "sh" (.lit 4),   -- 554
      .jmp 556,   -- 555
      .br (.eq (.var "b") (.sym "'P'" 80)) 559,   -- 556
      .assign "sh" (.lit 5),   -- 557
      .jmp 559,   -- 558
      .br (.eq (.var "b") (.sym "'E'" 69)) 562,   -- 559
      .assign "sh" (.lit 6),   -- 560
      .jmp 562,   -- 561
      .br (.eq (.var "b") (.sym "'k'" 107)) 565,   -- 562
      .assign "sh" (.lit 1),   -- 563
      .jmp 565,   -- 564
      .br (.eq (.var "b") (.sym "'m'" 109)) 568,   -- 565
      .assign "sh" (.lit 2),   -- 566
      .jmp 568,   -- 567
      .br (.eq (.var "b") (.sym "'g'" 103)) 571,   -- 568
      .assign "sh" (.lit 3),   -- 569
      .jmp 571,   -- 570
      .br (.eq (.var "b") (.sym "'t'" 116)) 574,   -- 571
      .assign "sh" (.lit 4),   -- 572
      .jmp 574,   -- 573
      .br (.eq (.var "b") (.sym "'p'" 112)) 577,   -- 574
      .assign "sh" (.lit 5),   -- 575
      .jmp 577,   -- 576
      .br (.eq (.var "b") (.sym "'e'" 101)) 580,   -- 577
      .assign "sh" (.lit 6),   -- 578
      .jmp 580,   -- 579
      .br (.lt (.lit 0) (.var "sh")) 619,   -- 580
      .br (.and (.lt (.lit 0) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 587,   -- 581
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 582
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 586,   -- 583
      .assign "mbad" (.lit 1),   -- 584
      .jmp 586,   -- 585
      .jmp 587,   -- 586
      .br (.and (.lt (.lit 1) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 593,   -- 587
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 588
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 592,   -- 589
      .assign "mbad" (.lit 1),   -- 590
      .jmp 592,   -- 591
      .jmp 593,   -- 592
      .br (.and (.lt (.lit 2) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 599,   -- 593
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 594
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 598,   -- 595
      .assign "mbad" (.lit 1),   -- 596
      .jmp 598,   -- 597
      .jmp 599,   -- 598
      .br (.and (.lt (.lit 3) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 605,   -- 599
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 600
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 604,   -- 601
      .assign "mbad" (.lit 1),   -- 602
      .jmp 604,   -- 603
      .jmp 605,   -- 604
      .br (.and (.lt (.lit 4) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 611,   -- 605
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 606
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 610,   -- 607
      .assign "mbad" (.lit 1),   -- 608
      .jmp 610,   -- 609
      .jmp 611,   -- 610
      .br (.and (.lt (.lit 5) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 617,   -- 611
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 612
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 616,   -- 613
      .assign "mbad" (.lit 1),   -- 614
      .jmp 616,   -- 615
      .jmp 617,   -- 616
      .assign "mph" (.lit 4),   -- 617
      .jmp 624,   -- 618
      .br (.eq (.var "b") (.sym "'%'" 37)) 623,   -- 619
      .assign "mpct" (.lit 1),   -- 620
      .assign "mph" (.lit 5),   -- 621
      .jmp 624,   -- 622
      .assign "mbad" (.lit 1),   -- 623
      .jmp 820,   -- 624
      .br (.eq (.var "mph") (.lit 1)) 715,   -- 625
      .br (.or (.eq (.var "b") (.sym "'x'" 120)) (.eq (.var "b") (.sym "'X'" 88))) 629,   -- 626
      .assign "mph" (.lit 2),   -- 627
      .jmp 714,   -- 628
      .br (.lt (.var "d") (.lit 8)) 633,   -- 629
      .assign "mval" (.var "d"),   -- 630
      .assign "mph" (.lit 3),   -- 631
      .jmp 714,   -- 632
      .assign "sh" (.lit 0),   -- 633
      .br (.eq (.var "b") (.sym "'K'" 75)) 637,   -- 634
      .assign "sh" (.lit 1),   -- 635
      .jmp 637,   -- 636
      .br (.eq (.var "b") (.sym "'M'" 77)) 640,   -- 637
      .assign "sh" (.lit 2),   -- 638
      .jmp 640,   -- 639
      .br (.eq (.var "b") (.sym "'G'" 71)) 643,   -- 640
      .assign "sh" (.lit 3),   -- 641
      .jmp 643,   -- 642
      .br (.eq (.var "b") (.sym "'T'" 84)) 646,   -- 643
      .assign "sh" (.lit 4),   -- 644
      .jmp 646,   -- 645
      .br (.eq (.var "b") (.sym "'P'" 80)) 649,   -- 646
      .assign "sh" (.lit 5),   -- 647
      .jmp 649,   -- 648
      .br (.eq (.var "b") (.sym "'E'" 69)) 652,   -- 649
      .assign "sh" (.lit 6),   -- 650
      .jmp 652,   -- 651
      .br (.eq (.var "b") (.sym "'k'" 107)) 655,   -- 652
      .assign "sh" (.lit 1),   -- 653
      .jmp 655,   -- 654
      .br (.eq (.var "b") (.sym "'m'" 109)) 658,   -- 655
      .assign "sh" (.lit 2),   -- 656
      .jmp 658,   -- 657
      .br (.eq (.var "b") (.sym "'g'" 103)) 661,   -- 658
      .assign "sh" (.lit 3),   -- 659
      .jmp 661,   -- 660
      .br (.eq (.var "b") (.sym "'t'" 116)) 664,   -- 661
      .assign "sh" (.lit 4),   -- 662
      .jmp 664,   -- 663
      .br (.eq (.var "b") (.sym "'p'" 112)) 667,   -- 664
      .assign "sh" (.lit 5),   -- 665
      .jmp 667,   -- 666
      .br (.eq (.var "b") (.sym "'e'" 101)) 670,   -- 667
      .assign "sh" (.lit 6),   -- 668
      .jmp 670,   -- 669
      .br (.lt (.lit 0) (.var "sh")) 709,   -- 670
      .br (.and (.lt (.lit 0) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 677,   -- 671
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 672
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 676,   -- 673
      .assign "mbad" (.lit 1),   -- 674
      .jmp 676,   -- 675
      .jmp 677,   -- 676
      .br (.and (.lt (.lit 1) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 683,   -- 677
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 678
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 682,   -- 679
      .assign "mbad" (.lit 1),   -- 680
      .jmp 682,   -- 681
      .jmp 683,   -- 682
      .br (.and (.lt (.lit 2) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 689,   -- 683
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 684
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 688,   -- 685
      .assign "mbad" (.lit 1),   -- 686
      .jmp 688,   -- 687
      .jmp 689,   -- 688
      .br (.and (.lt (.lit 3) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 695,   -- 689
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 690
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 694,   -- 691
      .assign "mbad" (.lit 1),   -- 692
      .jmp 694,   -- 693
      .jmp 695,   -- 694
      .br (.and (.lt (.lit 4) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 701,   -- 695
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 696
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 700,   -- 697
      .assign "mbad" (.lit 1),   -- 698
      .jmp 700,   -- 699
      .jmp 701,   -- 700
      .br (.and (.lt (.lit 5) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 707,   -- 701
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 702
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 706,   -- 703
      .assign "mbad" (.lit 1),   -- 704
      .jmp 706,   -- 705
      .jmp 707,   -- 706
      .assign "mph" (.lit 4),   -- 707
      .jmp 714,   -- 708
      .br (.eq (.var "b") (.sym "'%'" 37)) 713,   -- 709
      .assign "mpct" (.lit 1),   -- 710
      .assign "mph" (.lit 5),   -- 711
      .jmp 714,   -- 712
      .assign "mbad" (.lit 1),   -- 713
      .jmp 820,   -- 714
      .br (.eq (.var "mph") (.lit 2)) 723,   -- 715
      .br (.lt (.var "d") (.lit 16)) 721,   -- 716
      .assign "mb" (.lit 16),   -- 717
      .assign "mval" (.var "d"),   -- 718
      .assign "mph" (.lit 3),   -- 719
      .jmp 722,   -- 720
      .assign "mbad" (.lit 1),   -- 721
      .jmp 820,   -- 722
      .br (.eq (.var "mph") (.lit 3)) 812,   -- 723
      .br (.lt (.var "d") (.var "mb")) 730,   -- 724
      .assign "mval" (.add (.mul (.var "mval") (.var "mb")) (.var "d")),   -- 725
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 729,   -- 726
      .assign "mbad" (.lit 1),   -- 727
      .jmp 729,   -- 728
      .jmp 811,   -- 729
      .assign "sh" (.lit 0),   -- 730
      .br (.eq (.var "b") (.sym "'K'" 75)) 734,   -- 731
      .assign "sh" (.lit 1),   -- 732
      .jmp 734,   -- 733
      .br (.eq (.var "b") (.sym "'M'" 77)) 737,   -- 734
      .assign "sh" (.lit 2),   -- 735
      .jmp 737,   -- 736
      .br (.eq (.var "b") (.sym "'G'" 71)) 740,   -- 737
      .assign "sh" (.lit 3),   -- 738
      .jmp 740,   -- 739
      .br (.eq (.var "b") (.sym "'T'" 84)) 743,   -- 740
      .assign "sh" (.lit 4),   -- 741
      .jmp 743,   -- 742
      .br (.eq (.var "b") (.sym "'P'" 80)) 746,   -- 743
      .assign "sh" (.lit 5),   -- 744
      .jmp 746,   -- 745
      .br (.eq (.var "b") (.sym "'E'" 69)) 749,   -- 746
      .assign "sh" (.lit 6),   -- 747
      .jmp 749,   -- 748
      .br (.eq (.var "b") (.sym "'k'" 107)) 752,   -- 749
      .assign "sh" (.lit 1),   -- 750
      .jmp 752,   -- 751
      .br (.eq (.var "b") (.sym "'m'" 109)) 755,   -- 752
      .assign "sh" (.lit 2),   -- 753
      .jmp 755,   -- 754
      .br (.eq (.var "b") (.sym "'g'" 103)) 758,   -- 755
      .assign "sh" (.lit 3),   -- 756
      .jmp 758,   -- 757
      .br (.eq (.var "b") (.sym "'t'" 116)) 761,   -- 758
      .assign "sh" (.lit 4),   -- 759
      .jmp 761,   -- 760
      .br (.eq (.var "b") (.sym "'p'" 112)) 764,   -- 761
      .assign "sh" (.lit 5),   -- 762
      .jmp 764,   -- 763
      .br (.eq (.var "b") (.sym "'e'" 101)) 767,   -- 764
      .assign "sh" (.lit 6),   -- 765
      .jmp 767,   -- 766
      .br (.lt (.lit 0) (.var "sh")) 806,   -- 767
      .br (.and (.lt (.lit 0) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 774,   -- 768
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 769
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 773,   -- 770
      .assign "mbad" (.lit 1),   -- 771
      .jmp 773,   -- 772
      .jmp 774,   -- 773
      .br (.and (.lt (.lit 1) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 780,   -- 774
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 775
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 779,   -- 776
      .assign "mbad" (.lit 1),   -- 777
      .jmp 779,   -- 778
      .jmp 780,   -- 779
      .br (.and (.lt (.lit 2) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 786,   -- 780
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 781
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 785,   -- 782
      .assign "mbad" (.lit 1),   -- 783
      .jmp 785,   -- 784
      .jmp 786,   -- 785
      .br (.and (.lt (.lit 3) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 792,   -- 786
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 787
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 791,   -- 788
      .assign "mbad" (.lit 1),   -- 789
      .jmp 791,   -- 790
      .jmp 792,   -- 791
      .br (.and (.lt (.lit 4) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 798,   -- 792
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 793
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 797,   -- 794
      .assign "mbad" (.lit 1),   -- 795
      .jmp 797,   -- 796
      .jmp 798,   -- 797
      .br (.and (.lt (.lit 5) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 804,   -- 798
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 799
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 803,   -- 800
      .assign "mbad" (.lit 1),   -- 801
      .jmp 803,   -- 802
      .jmp 804,   -- 803
      .assign "mph" (.lit 4),   -- 804
      .jmp 811,   -- 805
      .br (.eq (.var "b") (.sym "'%'" 37)) 810,   -- 806
      .assign "mpct" (.lit 1),   -- 807
      .assign "mph" (.lit 5),   -- 808
      .jmp 811,   -- 809
      .assign "mbad" (.lit 1),   -- 810
      .jmp 820,   -- 811
      .br (.eq (.var "mph") (.lit 4)) 819,   -- 812
      .br (.eq (.var "b") (.sym "'%'" 37)) 817,   -- 813
      .assign "mpct" (.lit 1),   -- 814
      .assign "mph" (.lit 5),   -- 815
      .jmp 818,   -- 816
      .assign "mbad" (.lit 1),   -- 817
      .jmp 820,   -- 818
      .assign "mbad" (.lit 1),   -- 819
      .jmp 821,   -- 820
      .assign "vlen" (.add (.var "vlen") (.lit 1)),   -- 821
      .assign "i" (.add (.var "i") (.lit 1)),   -- 822
      .jmp 62,   -- 823
      .store (Ref.at "o_bk" (.var "o")) (.var "bk"),   -- 824
      .store (Ref.at "o_bv" (.var "o")) (.var "bv"),   -- 825
      .store (Ref.at "o_ino" (.var "o")) (.var "ino"),   -- 826
      .store (Ref.at "o_ino_set" (.var "o")) (.var "ino_set"),   -- 827
      .store (Ref.at "o_mode" (.var "o")) (.var "mode"),   -- 828
      .store (Ref.at "o_mode_set" (.var "o")) (.var "mode_set"),   -- 829
      .store (Ref.at "o_uid" (.var "o")) (.var "uid"),   -- 830
      .store (Ref.at "o_uid_set" (.var "o")) (.var "uid_set"),   -- 831
      .store (Ref.at "o_gid" (.var "o")) (.var "gid"),   -- 832
      .store (Ref.at "o_gid_set" (.var "o")) (.var "gid_set"),   -- 833
      .store (Ref.at "o_nsrc" (.var "o")) (.var "nsrc"),   -- 834
      .store (Ref.at "o_sbro" (.var "o")) (.var "sbro"),   -- 835
      .store (Ref.at "o_sbsync" (.var "o")) (.var "sbsync"),   -- 836
      .store (Ref.at "o_sbmand" (.var "o")) (.var "sbmand")   -- 837
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

/-! ## The listing's shape -/

def loopH : Nat := 62
def loopJ : Nat := 822
def progN : Nat := 838
/-- The loop's instructions a byte, and the rest (the prelude's 62
and the stores' 15). -/
def optsW : Nat := 762
def optsC : Nat := 77

def basic : Instr → Bool
  | .assign _ _ | .load _ _ | .store _ _ | .br _ _ | .jmp _ => true
  | _ => false

def writes : Instr → Option String
  | .assign x _ => some x
  | .load x _ => some x
  | _ => none

def target : Instr → Option Nat
  | .br _ t => some t
  | .jmp t => some t
  | _ => none

def loadsByte : Instr → Bool
  | .load _ r => r.name == "pbyte"
  | _ => false

/-- A move from p to t goes forward and stays in p's part: before the
loop, its body, or after it. -/
def fwd (p t : Nat) : Bool :=
  decide (p < t) && (if p < loopH then decide (t < loopH) else if p ≤ loopJ then decide (t ≤ loopJ)
    else decide (t ≤ progN))

def ok (p : Nat) (ins : Instr) : Bool :=
  basic ins &&
  (match writes ins with
   | some x => (x != "i" && x != "s" && x != "len") || p == 61 || p == loopJ
   | none => true) &&
  (!loadsByte ins || p == 64) &&
  (match target ins with
   | some t => fwd p t || p == loopH || p == loopJ + 1
   | none => true)

/-- `ok` of every instruction of `l`, the first at pc `p`: one pass
down the list, where `table`'s statement indexes it afresh at each
pc (twice the listing of fuse_opts_run's passed lean's memory cap
so). -/
def okAll : Nat → List Instr → Bool
  | _, [] => true
  | p, ins :: r => ok p ins && okAll (p + 1) r

theorem okAll_get : ∀ (l : List Instr) (p q : Nat), okAll p l = true → q < l.length →
    ok (p + q) (l[q]?.getD .fence) = true
  | [], _, _, _, h => absurd h (by simp)
  | ins :: r, p, 0, h, _ => by
    simp only [okAll, Bool.and_eq_true] at h
    simpa using h.1
  | ins :: r, p, q + 1, h, hq => by
    simp only [okAll, Bool.and_eq_true] at h
    have := okAll_get r (p + 1) q h.2 (by simp at hq; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 q] using this

set_option maxRecDepth 100000 in
theorem progL_len : progL.length = progN := by decide

set_option maxRecDepth 200000 in
theorem okAll_progL : okAll 0 progL = true := by decide +kernel

theorem table : ∀ p, p < progN → ok p (progL[p]?.getD .fence) = true := by
  intro p hp
  have := okAll_get progL 0 p okAll_progL (by rw [progL_len]; exact hp)
  simpa using this

set_option maxRecDepth 100000 in
theorem at61 : progL[61]? = some (.assign "i" (.lit 0)) := by decide
set_option maxRecDepth 100000 in
theorem at62 : progL[62]? =
    some (.br (.and (.lt (.var "i") (.add (.var "len") (.lit 1))) (.eq (.var "err") (.lit 0))) 824) := by decide
set_option maxRecDepth 100000 in
theorem at63 : progL[63]? = some (.br (.lt (.var "i") (.var "len")) 66) := by decide
set_option maxRecDepth 100000 in
theorem at64 : progL[64]? = some (.load "b" (Ref.at "pbyte" (.add (.var "s") (.var "i")))) := by decide
set_option maxRecDepth 100000 in
theorem at822 : progL[822]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by decide
set_option maxRecDepth 100000 in
theorem at823 : progL[823]? = some (.jmp 62) := by decide

/-! ## The invariant and the measure -/

/-- With `s0` and `len0` the string's address and length. -/
def Inv (s0 n0 : Nat) (c : Cpu) : Prop :=
  c.l "s" = s0 ∧ c.l "len" = n0 ∧ c.pc ≤ progN ∧
  (loopH ≤ c.pc → c.pc ≤ loopJ + 1 → c.l "i" ≤ n0 + 1) ∧
  (loopH < c.pc → c.pc ≤ loopJ → c.l "i" ≤ n0) ∧
  (c.pc = 64 → c.l "i" < n0)

/-- The instructions left, at most. -/
def mu (n0 : Nat) (c : Cpu) : Nat :=
  if c.pc < loopH then (n0 + 2) * optsW + 15 + (loopH - c.pc)
  else if c.pc ≤ loopJ then (n0 + 1 - c.l "i") * optsW + (loopJ + 2 - c.pc) + 15
  else if c.pc = loopJ + 1 then (n0 + 1 - c.l "i") * optsW + optsW + 1 + 15
  else progN - c.pc

def Inside (s0 n0 : Nat) (t : List Nat) : Prop := ∀ b, b ∈ t → s0 ≤ b ∧ b < s0 + n0

/-- A move forward that stays in its part, writing none of `s`,
`len`, `i` and landing on no read: `Inv` stays and `mu` goes down. -/
theorem fwd_good {s0 n0 : Nat} {c c' : Cpu} (hI : Inv s0 n0 c)
    (hs : c'.l "s" = c.l "s") (hn : c'.l "len" = c.l "len") (hi : c'.l "i" = c.l "i")
    (hlt : c.pc < c'.pc) (hle : c'.pc ≤ progN) (hpre : c.pc < loopH → c'.pc < loopH)
    (hbody : loopH ≤ c.pc → c.pc ≤ loopJ → c'.pc ≤ loopJ) (hx : c.pc ≠ loopH) (h64 : c'.pc ≠ 64) :
    Inv s0 n0 c' ∧ mu n0 c' < mu n0 c := by
  obtain ⟨a, b, _, d, e, _⟩ := hI
  simp only [Inv, mu, loopH, loopJ, progN, optsW] at *
  refine ⟨⟨by rw [hs, a], by rw [hn, b], hle, fun h h' => ?_, fun h h' => ?_, fun h => absurd h h64⟩, ?_⟩
  · rw [hi]; by_cases hc : c.pc < 62
    · have := hpre hc; omega
    · exact d (by omega) (by have := hbody (by omega); omega)
  · rw [hi]; by_cases hc : c.pc < 62
    · have := hpre hc; omega
    · exact e (by omega) (by have := hbody (by omega); omega)
  · rw [hi]
    by_cases hc : c.pc < 62
    · have h' := hpre hc
      simp only [hc, h', ↓reduceIte]; omega
    · by_cases hc2 : c.pc ≤ 822
      · have h3 := hbody (by omega) hc2
        have h4 := e (by omega) hc2
        have h5 : ¬ c'.pc < 62 := by omega
        simp only [hc, hc2, h3, h5, ↓reduceIte]; omega
      · have h5 : ¬ c'.pc < 62 := by omega
        have h6 : ¬ c'.pc ≤ 822 := by omega
        have h7 : ¬ c'.pc = 823 := by omega
        by_cases h8 : c.pc = 823
        · simp [hc, hc2, h5, h6, h7, h8]; omega
        · simp [hc, hc2, h5, h6, h7, h8]; omega

theorem ins_eq {p : Nat} {ins a : Instr} (h : progL[p]? = some ins) (ha : progL[p]? = some a) : ins = a :=
  Option.some.inj (h.symm.trans ha)

/-- A special step's goals, by computation: every word the step
leaves named, and the arithmetic. -/
macro "fin" : tactic =>
  `(tactic| (simp_all [Inv, mu, loopH, loopJ, progN, optsW, upd_apply, Expr.eval] <;> omega))

/-- One step from a state with `Inv`, not past the end. -/
theorem step_good (g : Store) (c : Cpu) (t : List Nat) (s0 n0 : Nat) (hI : Inv s0 n0 c)
    (hpc : c.pc < progN) (ht : Inside s0 n0 t) :
    Inv s0 n0 (step1 progL (g, c, t)).2.1 ∧ mu n0 (step1 progL (g, c, t)).2.1 < mu n0 c ∧
      Inside s0 n0 (step1 progL (g, c, t)).2.2 := by
  have hok := table c.pc hpc
  have hlen : c.pc < progL.length := by rw [progL_len]; exact hpc
  obtain ⟨ins, hins⟩ : ∃ ins, progL[c.pc]? = some ins := ⟨_, List.getElem?_eq_getElem hlen⟩
  rw [hins] at hok
  simp only [Option.getD_some] at hok
  simp only [step1, hins]
  have hI' := hI
  obtain ⟨hs, hn, hle, h1, h2, h3⟩ := hI'
  simp only [loopH, loopJ, progN] at h1 h2 hle hpc
  -- The six instructions the loop is made of.
  by_cases e61 : c.pc = 61
  · have := ins_eq hins (e61 ▸ at61); subst this
    simp only [execInstr, rd, List.append_nil]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  by_cases e62 : c.pc = 62
  · have := ins_eq hins (e62 ▸ at62); subst this
    have hi := h1 (by omega) (by omega)
    simp only [execInstr, rd, List.append_nil]
    by_cases hc : c.l "i" < c.l "len" + 1 ∧ c.l "err" = 0
    · have hc' : Cond.eval c (.and (.lt (.var "i") (.add (.var "len") (.lit 1))) (.eq (.var "err") (.lit 0))) = true := by
        simp [Cond.eval, Expr.eval, hc.1, hc.2]
      simp only [hc', ite_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
    · have hc' : Cond.eval c (.and (.lt (.var "i") (.add (.var "len") (.lit 1))) (.eq (.var "err") (.lit 0))) = false := by
        have : ¬ c.l "i" < c.l "len" + 1 ∨ c.l "err" ≠ 0 := by omega
        rcases this with h | h <;> simp [Cond.eval, Expr.eval, h]
      simp only [hc']
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  by_cases e63 : c.pc = 63
  · have := ins_eq hins (e63 ▸ at63); subst this
    have hi := h2 (by omega) (by omega)
    simp only [execInstr, rd, List.append_nil]
    by_cases hc : c.l "i" < c.l "len"
    · have hc' : Cond.eval c (.lt (.var "i") (.var "len")) = true := by simp [Cond.eval, Expr.eval, hc]
      simp only [hc', ite_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
    · have hc' : Cond.eval c (.lt (.var "i") (.var "len")) = false := by simp [Cond.eval, Expr.eval, hc]
      simp only [hc']
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  by_cases e64 : c.pc = 64
  · have := ins_eq hins (e64 ▸ at64); subst this
    have hi := h3 e64
    have hi2 := h2 (by omega) (by omega)
    simp only [execInstr]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    any_goals fin
    intro b hb
    simp only [rd, Ref.at_name, ite_true, Ref.eval_at, Expr.eval, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hb
    · exact ht b hb
    · rw [hb, hs]; omega
  by_cases e822 : c.pc = 822
  · have := ins_eq hins (e822 ▸ at822); subst this
    have hi := h2 (by omega) (by omega)
    simp only [execInstr, rd, List.append_nil]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  by_cases e823 : c.pc = 823
  · have := ins_eq hins (e823 ▸ at823); subst this
    have hi := h1 (by omega) (by omega)
    simp only [execInstr, rd, List.append_nil]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  -- Every other instruction: forward, in its part, writing no `i`, `s` or `len`, reading no byte.
  have hfwd : ∀ tg, fwd c.pc tg = true → c.pc < tg ∧ (c.pc < loopH → tg < loopH) ∧
      (loopH ≤ c.pc → c.pc ≤ loopJ → tg ≤ loopJ) ∧ tg ≤ progN := by
    intro tg h
    simp only [fwd, Bool.and_eq_true, decide_eq_true_eq, loopH, loopJ, progN] at h ⊢
    obtain ⟨a, b⟩ := h
    by_cases p1 : c.pc < 62
    · simp only [p1, ↓reduceIte] at b
      have := of_decide_eq_true b
      exact ⟨a, fun _ => this, fun h _ => absurd h (by omega), by omega⟩
    · by_cases p2 : c.pc ≤ 822
      · simp only [p1, p2, ↓reduceIte] at b
        have := of_decide_eq_true b
        exact ⟨a, fun h => absurd h p1, fun _ _ => this, by omega⟩
      · simp only [p1, p2, ↓reduceIte] at b
        exact ⟨a, fun h => absurd h p1, fun _ h => absurd h p2, of_decide_eq_true b⟩
  have go : ∀ c' : Cpu, c'.l "s" = c.l "s" → c'.l "len" = c.l "len" → c'.l "i" = c.l "i" →
      (c.pc < c'.pc ∧ (c.pc < loopH → c'.pc < loopH) ∧ (loopH ≤ c.pc → c.pc ≤ loopJ → c'.pc ≤ loopJ) ∧
        c'.pc ≤ progN) →
      Inv s0 n0 c' ∧ mu n0 c' < mu n0 c ∧ Inside s0 n0 t := by
    intro c' a b d ⟨e, f, k, l⟩
    have := fwd_good hI a b d e l f k (by simp only [loopH]; omega)
      (by simp only [loopH, loopJ] at f k; omega)
    exact ⟨this.1, this.2, ht⟩
  have seq : (c.pc < c.pc + 1 ∧ (c.pc < loopH → c.pc + 1 < loopH) ∧
      (loopH ≤ c.pc → c.pc ≤ loopJ → c.pc + 1 ≤ loopJ) ∧ c.pc + 1 ≤ progN) := by
    simp only [loopH, loopJ, progN]; omega
  cases ins with
  | assign x e =>
    simp [ok, basic, writes, loadsByte, target, e61, e822, loopJ] at hok
    simp only [execInstr, rd, List.append_nil]
    exact go _ (by simp [upd_apply, Ne.symm hok.1.2]) (by simp [upd_apply, Ne.symm hok.2])
      (by simp [upd_apply, Ne.symm hok.1.1]) seq
  | load x r =>
    simp [ok, basic, writes, loadsByte, target, e61, e822, e64, loopJ] at hok
    have hr : rd c (.load x r) = [] := by simp [rd, hok.2]
    simp only [execInstr, hr, List.append_nil]
    exact go _ (by simp [upd_apply, Ne.symm hok.1.1.2]) (by simp [upd_apply, Ne.symm hok.1.2])
      (by simp [upd_apply, Ne.symm hok.1.1.1]) seq
  | store r e =>
    simp only [execInstr, rd, List.append_nil]
    exact go _ rfl rfl rfl seq
  | br cond tg =>
    simp [ok, basic, writes, loadsByte, target, e62, e823, loopH, loopJ] at hok
    have hf := hfwd tg hok
    simp only [execInstr, rd, List.append_nil]
    cases Cond.eval c cond
    · exact go { c with pc := tg } rfl rfl rfl hf
    · exact go { c with pc := c.pc + 1 } rfl rfl rfl seq
  | jmp tg =>
    simp [ok, basic, writes, loadsByte, target, e62, e823, loopH, loopJ] at hok
    have hf := hfwd tg hok
    simp only [execInstr, rd, List.append_nil]
    exact go { c with pc := tg } rfl rfl rfl hf
  | _ => simp [ok, basic] at hok

/-! ## The runs -/

theorem step1_past {g : Store} {c : Cpu} {t : List Nat} (h : progN ≤ c.pc) : step1 progL (g, c, t) = (g, c, t) := by
  have : progL[c.pc]? = none := by rw [List.getElem?_eq_none]; rw [progL_len]; exact h
  simp [step1, this]

/-- Any number of steps from a state with `Inv`: `Inv` and the trace
stay, and every step not past the end takes one off `mu`. -/
theorem run_good (s0 n0 : Nat) :
    ∀ (k : Nat) (g : Store) (c : Cpu) (t : List Nat), Inv s0 n0 c → Inside s0 n0 t →
      Inv s0 n0 (run progL k (g, c, t)).2.1 ∧ Inside s0 n0 (run progL k (g, c, t)).2.2 ∧
      ((run progL k (g, c, t)).2.1.pc < progN → mu n0 (run progL k (g, c, t)).2.1 + k ≤ mu n0 c)
  | 0, g, c, t, hI, ht => ⟨hI, ht, fun _ => by simp [run]⟩
  | k + 1, g, c, t, hI, ht => by
    simp only [run]
    by_cases hpc : c.pc < progN
    · have hst := step_good g c t s0 n0 hI hpc ht
      revert hst
      generalize step1 progL (g, c, t) = st
      obtain ⟨g', c', t'⟩ := st
      intro ⟨hI', hmu, ht'⟩
      dsimp only at hI' hmu ht' ⊢
      obtain ⟨a, b, d⟩ := run_good s0 n0 k g' c' t' hI' ht'
      exact ⟨a, b, fun h => by have := d h; omega⟩
    · have he := step1_past (g := g) (t := t) (show progN ≤ c.pc by omega)
      have hn : progL[c.pc]? = none := List.getElem?_eq_none (by rw [progL_len]; omega)
      rw [he, run_end (s := (g, c, t)) hn]
      exact ⟨hI, ht, fun h => absurd h hpc⟩

theorem mu_pos (n0 : Nat) (c : Cpu) (h : c.pc < progN) : 0 < mu n0 c := by
  simp only [mu, progN, loopH, loopJ] at *
  by_cases a : c.pc < 62
  · simp only [a, ↓reduceIte]; omega
  · by_cases b : c.pc ≤ 822
    · simp only [a, b, ↓reduceIte]; omega
    · by_cases d : c.pc = 822 + 1
      · simp [a, b, d]
      · simp only [a, b, d, ↓reduceIte]; omega

theorem inv_init (c : Cpu) (hpc : c.pc = 0) : Inv (c.l "s") (c.l "len") c := by
  simp [Inv, hpc, loopH, progN]

/-! ## The theorems -/

/-- Every byte the parser reads is inside the string: at `s + i`
with `i < len`. -/
theorem opts_inside (g : Store) (c : Cpu) (hpc : c.pc = 0) (k : Nat) :
    ∀ b, b ∈ (run prog k (g, c, [])).2.2 → c.l "s" ≤ b ∧ b < c.l "s" + c.l "len" := by
  rw [prog_eq]
  exact (run_good (c.l "s") (c.l "len") k g c [] (inv_init c hpc) (by simp [Inside])).2.1

/-- The parser is done (its pc past its last instruction) within
`(len + 2) * optsW + optsC` instructions. -/
theorem opts_ends (g : Store) (c : Cpu) (hpc : c.pc = 0) :
    (run prog ((c.l "len" + 2) * optsW + optsC) (g, c, [])).2.1.pc = progN := by
  rw [prog_eq]
  obtain ⟨⟨_, _, hle, _⟩, _, d⟩ :=
    run_good (c.l "s") (c.l "len") ((c.l "len" + 2) * optsW + optsC) g c [] (inv_init c hpc) (by simp [Inside])
  by_cases hne : (run progL ((c.l "len" + 2) * optsW + optsC) (g, c, [])).2.1.pc = progN
  · exact hne
  exfalso
  have hlt : (run progL ((c.l "len" + 2) * optsW + optsC) (g, c, [])).2.1.pc < progN := by omega
  have h1 := d hlt
  have h0 : mu (c.l "len") c = (c.l "len" + 2) * optsW + optsC := by
    simp [mu, hpc, loopH, optsW, optsC] <;> omega
  have h2 := mu_pos (c.l "len") _ hlt
  omega

end Files.TmpfsOpts
