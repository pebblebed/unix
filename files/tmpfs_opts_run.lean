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
  most `optsW` (756) a byte and one more round for TMPFS_END past the
  end, the rest `optsC` (71). With the dispatcher's bound on the
  string (SCRATCH_LEN, 512 bytes with its NUL) that is a constant.

How. The listing (`prog_eq`) has one loop: its test at `loopH` (59),
the byte read at 61 only while `i < len` (60's test), `i` counted
up at `loopJ` (813) and the jump back at 814; before it, assignments
only, the last `i = 0` (58); after it, the stores of the results
(815 to 825). `table`, decided in one pass down the listing
(`okAll`, then `okAll_get` to each pc), says of each
instruction what the argument needs: only those five kinds of
instruction; none but 58 and 813 writes `i`, and none writes `s` or
`len`; none but 61 reads a byte; every branch and jump other than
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
      .assign "nsrc" (.var "src0"),   -- 11
      .assign "b" (.lit 0),   -- 12
      .assign "d" (.lit 0),   -- 13
      .assign "go" (.lit 0),   -- 14
      .assign "ok" (.lit 0),   -- 15
      .assign "sh" (.lit 0),   -- 16
      .assign "cm" (.lit 0),   -- 17
      .assign "e" (.lit 0),   -- 18
      .assign "g" (.lit 0),   -- 19
      .assign "st" (.lit 0),   -- 20
      .assign "klen" (.lit 0),   -- 21
      .assign "m0" (.lit 1),   -- 22
      .assign "m1" (.lit 1),   -- 23
      .assign "m2" (.lit 1),   -- 24
      .assign "m3" (.lit 1),   -- 25
      .assign "m4" (.lit 1),   -- 26
      .assign "m5" (.lit 1),   -- 27
      .assign "m6" (.lit 1),   -- 28
      .assign "m7" (.lit 1),   -- 29
      .assign "m8" (.lit 1),   -- 30
      .assign "m9" (.lit 1),   -- 31
      .assign "m10" (.lit 1),   -- 32
      .assign "m11" (.lit 1),   -- 33
      .assign "m12" (.lit 1),   -- 34
      .assign "m13" (.lit 1),   -- 35
      .assign "m14" (.lit 1),   -- 36
      .assign "m15" (.lit 1),   -- 37
      .assign "m16" (.lit 1),   -- 38
      .assign "m17" (.lit 1),   -- 39
      .assign "m18" (.lit 1),   -- 40
      .assign "m19" (.lit 1),   -- 41
      .assign "h0" (.lit 1),   -- 42
      .assign "h1" (.lit 1),   -- 43
      .assign "h2" (.lit 1),   -- 44
      .assign "h3" (.lit 1),   -- 45
      .assign "kid" (.lit 99),   -- 46
      .assign "vph" (.lit 0),   -- 47
      .assign "base" (.lit 0),   -- 48
      .assign "val" (.lit 0),   -- 49
      .assign "nd" (.lit 0),   -- 50
      .assign "vbad" (.lit 0),   -- 51
      .assign "vlen" (.lit 0),   -- 52
      .assign "mph" (.lit 0),   -- 53
      .assign "mb" (.lit 10),   -- 54
      .assign "mval" (.lit 0),   -- 55
      .assign "mpct" (.lit 0),   -- 56
      .assign "mbad" (.lit 0),   -- 57
      .assign "i" (.lit 0),   -- 58
      .br (.and (.lt (.var "i") (.add (.var "len") (.lit 1))) (.eq (.var "err") (.lit 0))) 815,   -- 59
      .br (.lt (.var "i") (.var "len")) 63,   -- 60
      .load "b" (Ref.at "pbyte" (.add (.var "s") (.var "i"))),   -- 61
      .jmp 64,   -- 62
      .assign "b" (.sym "TMPFS_END" 256),   -- 63
      .assign "e" (.lit 0),   -- 64
      .assign "g" (.lit 0),   -- 65
      .br (.eq (.var "cm") (.lit 1)) 72,   -- 66
      .br (.and (.lt (.lit 47) (.var "b")) (.lt (.var "b") (.lit 58))) 70,   -- 67
      .assign "g" (.lit 1),   -- 68
      .jmp 71,   -- 69
      .assign "e" (.lit 1),   -- 70
      .jmp 72,   -- 71
      .br (.eq (.var "b") (.sym "TMPFS_END" 256)) 75,   -- 72
      .assign "e" (.lit 1),   -- 73
      .jmp 75,   -- 74
      .assign "cm" (.lit 0),   -- 75
      .br (.eq (.var "g") (.lit 1)) 108,   -- 76
      .br (.eq (.var "st") (.lit 0)) 100,   -- 77
      .assign "m0" (.lit 0),   -- 78
      .assign "m1" (.lit 0),   -- 79
      .assign "m2" (.lit 0),   -- 80
      .assign "m3" (.lit 0),   -- 81
      .assign "m4" (.lit 0),   -- 82
      .assign "m5" (.lit 0),   -- 83
      .assign "m6" (.lit 0),   -- 84
      .assign "m7" (.lit 0),   -- 85
      .assign "m8" (.lit 0),   -- 86
      .assign "m9" (.lit 0),   -- 87
      .assign "m10" (.lit 0),   -- 88
      .assign "m11" (.lit 0),   -- 89
      .assign "m12" (.lit 0),   -- 90
      .assign "m13" (.lit 0),   -- 91
      .assign "m14" (.lit 0),   -- 92
      .assign "m15" (.lit 0),   -- 93
      .assign "m16" (.lit 0),   -- 94
      .assign "m17" (.lit 0),   -- 95
      .assign "m18" (.lit 0),   -- 96
      .assign "m19" (.lit 0),   -- 97
      .assign "klen" (.add (.var "klen") (.lit 1)),   -- 98
      .jmp 107,   -- 99
      .assign "h0" (.lit 0),   -- 100
      .assign "h1" (.lit 0),   -- 101
      .assign "h2" (.lit 0),   -- 102
      .assign "h3" (.lit 0),   -- 103
      .assign "vbad" (.lit 1),   -- 104
      .assign "mbad" (.lit 1),   -- 105
      .assign "vlen" (.add (.var "vlen") (.lit 1)),   -- 106
      .jmp 108,   -- 107
      .br (.eq (.var "e") (.lit 1)) 313,   -- 108
      .br (.and (.eq (.var "klen") (.lit 0)) (.eq (.var "st") (.lit 0))) 111,   -- 109
      .jmp 274,   -- 110
      .br (.eq (.var "st") (.lit 0)) 174,   -- 111
      .br (.and (.eq (.var "m0") (.lit 1)) (.eq (.var "klen") (.lit 4))) 115,   -- 112
      .assign "kid" (.lit 0),   -- 113
      .jmp 173,   -- 114
      .br (.and (.eq (.var "m1") (.lit 1)) (.eq (.var "klen") (.lit 9))) 118,   -- 115
      .assign "kid" (.lit 1),   -- 116
      .jmp 173,   -- 117
      .br (.and (.eq (.var "m2") (.lit 1)) (.eq (.var "klen") (.lit 9))) 121,   -- 118
      .assign "kid" (.lit 2),   -- 119
      .jmp 173,   -- 120
      .br (.and (.eq (.var "m3") (.lit 1)) (.eq (.var "klen") (.lit 4))) 124,   -- 121
      .assign "kid" (.lit 3),   -- 122
      .jmp 173,   -- 123
      .br (.and (.eq (.var "m4") (.lit 1)) (.eq (.var "klen") (.lit 3))) 127,   -- 124
      .assign "kid" (.lit 4),   -- 125
      .jmp 173,   -- 126
      .br (.and (.eq (.var "m5") (.lit 1)) (.eq (.var "klen") (.lit 3))) 130,   -- 127
      .assign "kid" (.lit 5),   -- 128
      .jmp 173,   -- 129
      .br (.and (.eq (.var "m6") (.lit 1)) (.eq (.var "klen") (.lit 4))) 133,   -- 130
      .assign "kid" (.lit 6),   -- 131
      .jmp 173,   -- 132
      .br (.and (.eq (.var "m7") (.lit 1)) (.eq (.var "klen") (.lit 7))) 136,   -- 133
      .assign "kid" (.lit 7),   -- 134
      .jmp 173,   -- 135
      .br (.and (.eq (.var "m8") (.lit 1)) (.eq (.var "klen") (.lit 7))) 139,   -- 136
      .assign "kid" (.lit 8),   -- 137
      .jmp 173,   -- 138
      .br (.and (.eq (.var "m9") (.lit 1)) (.eq (.var "klen") (.lit 6))) 142,   -- 139
      .assign "kid" (.lit 9),   -- 140
      .jmp 173,   -- 141
      .br (.and (.eq (.var "m10") (.lit 1)) (.eq (.var "klen") (.lit 6))) 145,   -- 142
      .assign "kid" (.lit 10),   -- 143
      .jmp 173,   -- 144
      .br (.and (.eq (.var "m11") (.lit 1)) (.eq (.var "klen") (.lit 7))) 148,   -- 145
      .assign "kid" (.lit 11),   -- 146
      .jmp 173,   -- 147
      .br (.and (.eq (.var "m12") (.lit 1)) (.eq (.var "klen") (.lit 8))) 151,   -- 148
      .assign "kid" (.lit 12),   -- 149
      .jmp 173,   -- 150
      .br (.and (.eq (.var "m13") (.lit 1)) (.eq (.var "klen") (.lit 4))) 154,   -- 151
      .assign "kid" (.lit 13),   -- 152
      .jmp 173,   -- 153
      .br (.and (.eq (.var "m14") (.lit 1)) (.eq (.var "klen") (.lit 2))) 157,   -- 154
      .assign "kid" (.lit 14),   -- 155
      .jmp 173,   -- 156
      .br (.and (.eq (.var "m15") (.lit 1)) (.eq (.var "klen") (.lit 4))) 160,   -- 157
      .assign "kid" (.lit 15),   -- 158
      .jmp 173,   -- 159
      .br (.and (.eq (.var "m16") (.lit 1)) (.eq (.var "klen") (.lit 5))) 163,   -- 160
      .assign "kid" (.lit 16),   -- 161
      .jmp 173,   -- 162
      .br (.and (.eq (.var "m17") (.lit 1)) (.eq (.var "klen") (.lit 10))) 166,   -- 163
      .assign "kid" (.lit 17),   -- 164
      .jmp 173,   -- 165
      .br (.and (.eq (.var "m18") (.lit 1)) (.eq (.var "klen") (.lit 6))) 169,   -- 166
      .assign "kid" (.lit 18),   -- 167
      .jmp 173,   -- 168
      .br (.and (.eq (.var "m19") (.lit 1)) (.eq (.var "klen") (.lit 2))) 172,   -- 169
      .assign "kid" (.lit 19),   -- 170
      .jmp 173,   -- 171
      .assign "kid" (.lit 99),   -- 172
      .jmp 174,   -- 173
      .assign "ok" (.lit 0),   -- 174
      .br (.or (.eq (.var "vph") (.lit 2)) (.eq (.var "vph") (.lit 5))) 178,   -- 175
      .assign "ok" (.lit 1),   -- 176
      .jmp 178,   -- 177
      .br (.and (.eq (.var "vph") (.lit 3)) (.lt (.lit 0) (.var "nd"))) 181,   -- 178
      .assign "ok" (.lit 1),   -- 179
      .jmp 181,   -- 180
      .br (.eq (.var "vbad") (.lit 0)) 183,   -- 181
      .jmp 184,   -- 182
      .assign "ok" (.lit 0),   -- 183
      .br (.eq (.var "kid") (.lit 0)) 194,   -- 184
      .br (.and (.and (.eq (.var "st") (.lit 1)) (.and (.lt (.lit 0) (.var "vlen")) (.and (.eq (.var "mbad") (.lit 0)) (.ne (.var "mph") (.lit 2))))) (.or (.eq (.var "mpct") (.lit 0)) (.lt (.var "mval") (.add (.sym "TMPFS_PCT_MAX" 1048576) (.lit 1))))) 192,   -- 185
      .br (.eq (.var "mpct") (.lit 0)) 189,   -- 186
      .assign "bk" (.lit 1),   -- 187
      .jmp 190,   -- 188
      .assign "bk" (.lit 2),   -- 189
      .assign "bv" (.var "mval"),   -- 190
      .jmp 193,   -- 191
      .assign "err" (.lit 1),   -- 192
      .jmp 274,   -- 193
      .br (.eq (.var "kid") (.lit 1)) 201,   -- 194
      .br (.and (.and (.eq (.var "st") (.lit 1)) (.and (.lt (.lit 0) (.var "vlen")) (.and (.eq (.var "mbad") (.lit 0)) (.ne (.var "mph") (.lit 2))))) (.eq (.var "mpct") (.lit 0))) 199,   -- 195
      .assign "bk" (.lit 3),   -- 196
      .assign "bv" (.var "mval"),   -- 197
      .jmp 200,   -- 198
      .assign "err" (.lit 1),   -- 199
      .jmp 274,   -- 200
      .br (.eq (.var "kid") (.lit 2)) 208,   -- 201
      .br (.and (.and (.eq (.var "st") (.lit 1)) (.and (.lt (.lit 0) (.var "vlen")) (.and (.eq (.var "mbad") (.lit 0)) (.ne (.var "mph") (.lit 2))))) (.eq (.var "mpct") (.lit 0))) 206,   -- 202
      .assign "ino" (.var "mval"),   -- 203
      .assign "ino_set" (.lit 1),   -- 204
      .jmp 207,   -- 205
      .assign "err" (.lit 1),   -- 206
      .jmp 274,   -- 207
      .br (.eq (.var "kid") (.lit 3)) 215,   -- 208
      .br (.and (.eq (.var "st") (.lit 1)) (.eq (.var "ok") (.lit 1))) 213,   -- 209
      .assign "mode" (.mod (.var "val") (.lit 4096)),   -- 210
      .assign "mode_set" (.lit 1),   -- 211
      .jmp 214,   -- 212
      .assign "err" (.lit 1),   -- 213
      .jmp 274,   -- 214
      .br (.eq (.var "kid") (.lit 4)) 222,   -- 215
      .br (.and (.and (.eq (.var "st") (.lit 1)) (.eq (.var "ok") (.lit 1))) (.ne (.var "val") (.sym "UINT32_MAX" 4294967295))) 220,   -- 216
      .assign "uid" (.var "val"),   -- 217
      .assign "uid_set" (.lit 1),   -- 218
      .jmp 221,   -- 219
      .assign "err" (.lit 1),   -- 220
      .jmp 274,   -- 221
      .br (.eq (.var "kid") (.lit 5)) 229,   -- 222
      .br (.and (.and (.eq (.var "st") (.lit 1)) (.eq (.var "ok") (.lit 1))) (.ne (.var "val") (.sym "UINT32_MAX" 4294967295))) 227,   -- 223
      .assign "gid" (.var "val"),   -- 224
      .assign "gid_set" (.lit 1),   -- 225
      .jmp 228,   -- 226
      .assign "err" (.lit 1),   -- 227
      .jmp 274,   -- 228
      .br (.eq (.var "kid") (.lit 6)) 234,   -- 229
      .br (.and (.eq (.var "st") (.lit 1)) (.or (.or (.or (.and (.eq (.var "h0") (.lit 1)) (.eq (.var "vlen") (.lit 5))) (.and (.eq (.var "h1") (.lit 1)) (.eq (.var "vlen") (.lit 6)))) (.and (.eq (.var "h2") (.lit 1)) (.eq (.var "vlen") (.lit 11)))) (.and (.eq (.var "h3") (.lit 1)) (.eq (.var "vlen") (.lit 6))))) 232,   -- 230
      .jmp 233,   -- 231
      .assign "err" (.lit 1),   -- 232
      .jmp 274,   -- 233
      .br (.eq (.var "kid") (.lit 7)) 239,   -- 234
      .br (.eq (.var "st") (.lit 0)) 237,   -- 235
      .jmp 238,   -- 236
      .assign "err" (.lit 1),   -- 237
      .jmp 274,   -- 238
      .br (.eq (.var "kid") (.lit 8)) 244,   -- 239
      .br (.eq (.var "st") (.lit 0)) 242,   -- 240
      .jmp 243,   -- 241
      .assign "err" (.lit 1),   -- 242
      .jmp 274,   -- 243
      .br (.eq (.var "kid") (.lit 9)) 249,   -- 244
      .br (.eq (.var "st") (.lit 0)) 247,   -- 245
      .jmp 248,   -- 246
      .assign "err" (.lit 1),   -- 247
      .jmp 274,   -- 248
      .br (.eq (.var "kid") (.lit 10)) 255,   -- 249
      .br (.and (.eq (.var "st") (.lit 1)) (.and (.lt (.lit 0) (.var "vlen")) (.eq (.var "nsrc") (.lit 0)))) 253,   -- 250
      .assign "nsrc" (.lit 1),   -- 251
      .jmp 254,   -- 252
      .assign "err" (.lit 1),   -- 253
      .jmp 274,   -- 254
      .br (.eq (.var "kid") (.lit 11)) 257,   -- 255
      .jmp 274,   -- 256
      .br (.eq (.var "kid") (.lit 12)) 259,   -- 257
      .jmp 274,   -- 258
      .br (.eq (.var "kid") (.lit 13)) 261,   -- 259
      .jmp 274,   -- 260
      .br (.eq (.var "kid") (.lit 14)) 263,   -- 261
      .jmp 274,   -- 262
      .br (.eq (.var "kid") (.lit 15)) 265,   -- 263
      .jmp 274,   -- 264
      .br (.eq (.var "kid") (.lit 16)) 267,   -- 265
      .jmp 274,   -- 266
      .br (.eq (.var "kid") (.lit 17)) 269,   -- 267
      .jmp 274,   -- 268
      .br (.eq (.var "kid") (.lit 18)) 271,   -- 269
      .jmp 274,   -- 270
      .br (.eq (.var "kid") (.lit 19)) 273,   -- 271
      .jmp 274,   -- 272
      .assign "err" (.lit 1),   -- 273
      .assign "st" (.lit 0),   -- 274
      .assign "klen" (.lit 0),   -- 275
      .assign "m0" (.lit 1),   -- 276
      .assign "m1" (.lit 1),   -- 277
      .assign "m2" (.lit 1),   -- 278
      .assign "m3" (.lit 1),   -- 279
      .assign "m4" (.lit 1),   -- 280
      .assign "m5" (.lit 1),   -- 281
      .assign "m6" (.lit 1),   -- 282
      .assign "m7" (.lit 1),   -- 283
      .assign "m8" (.lit 1),   -- 284
      .assign "m9" (.lit 1),   -- 285
      .assign "m10" (.lit 1),   -- 286
      .assign "m11" (.lit 1),   -- 287
      .assign "m12" (.lit 1),   -- 288
      .assign "m13" (.lit 1),   -- 289
      .assign "m14" (.lit 1),   -- 290
      .assign "m15" (.lit 1),   -- 291
      .assign "m16" (.lit 1),   -- 292
      .assign "m17" (.lit 1),   -- 293
      .assign "m18" (.lit 1),   -- 294
      .assign "m19" (.lit 1),   -- 295
      .assign "h0" (.lit 1),   -- 296
      .assign "h1" (.lit 1),   -- 297
      .assign "h2" (.lit 1),   -- 298
      .assign "h3" (.lit 1),   -- 299
      .assign "kid" (.lit 99),   -- 300
      .assign "vph" (.lit 0),   -- 301
      .assign "base" (.lit 0),   -- 302
      .assign "val" (.lit 0),   -- 303
      .assign "nd" (.lit 0),   -- 304
      .assign "vbad" (.lit 0),   -- 305
      .assign "vlen" (.lit 0),   -- 306
      .assign "mph" (.lit 0),   -- 307
      .assign "mb" (.lit 10),   -- 308
      .assign "mval" (.lit 0),   -- 309
      .assign "mpct" (.lit 0),   -- 310
      .assign "mbad" (.lit 0),   -- 311
      .jmp 313,   -- 312
      .br (.eq (.var "b") (.sym "TMPFS_END" 256)) 315,   -- 313
      .jmp 813,   -- 314
      .br (.eq (.var "b") (.sym "','" 44)) 318,   -- 315
      .assign "cm" (.lit 1),   -- 316
      .jmp 813,   -- 317
      .br (.eq (.var "st") (.lit 0)) 445,   -- 318
      .br (.eq (.var "b") (.sym "'='" 61)) 383,   -- 319
      .br (.and (.eq (.var "m0") (.lit 1)) (.eq (.var "klen") (.lit 4))) 323,   -- 320
      .assign "kid" (.lit 0),   -- 321
      .jmp 381,   -- 322
      .br (.and (.eq (.var "m1") (.lit 1)) (.eq (.var "klen") (.lit 9))) 326,   -- 323
      .assign "kid" (.lit 1),   -- 324
      .jmp 381,   -- 325
      .br (.and (.eq (.var "m2") (.lit 1)) (.eq (.var "klen") (.lit 9))) 329,   -- 326
      .assign "kid" (.lit 2),   -- 327
      .jmp 381,   -- 328
      .br (.and (.eq (.var "m3") (.lit 1)) (.eq (.var "klen") (.lit 4))) 332,   -- 329
      .assign "kid" (.lit 3),   -- 330
      .jmp 381,   -- 331
      .br (.and (.eq (.var "m4") (.lit 1)) (.eq (.var "klen") (.lit 3))) 335,   -- 332
      .assign "kid" (.lit 4),   -- 333
      .jmp 381,   -- 334
      .br (.and (.eq (.var "m5") (.lit 1)) (.eq (.var "klen") (.lit 3))) 338,   -- 335
      .assign "kid" (.lit 5),   -- 336
      .jmp 381,   -- 337
      .br (.and (.eq (.var "m6") (.lit 1)) (.eq (.var "klen") (.lit 4))) 341,   -- 338
      .assign "kid" (.lit 6),   -- 339
      .jmp 381,   -- 340
      .br (.and (.eq (.var "m7") (.lit 1)) (.eq (.var "klen") (.lit 7))) 344,   -- 341
      .assign "kid" (.lit 7),   -- 342
      .jmp 381,   -- 343
      .br (.and (.eq (.var "m8") (.lit 1)) (.eq (.var "klen") (.lit 7))) 347,   -- 344
      .assign "kid" (.lit 8),   -- 345
      .jmp 381,   -- 346
      .br (.and (.eq (.var "m9") (.lit 1)) (.eq (.var "klen") (.lit 6))) 350,   -- 347
      .assign "kid" (.lit 9),   -- 348
      .jmp 381,   -- 349
      .br (.and (.eq (.var "m10") (.lit 1)) (.eq (.var "klen") (.lit 6))) 353,   -- 350
      .assign "kid" (.lit 10),   -- 351
      .jmp 381,   -- 352
      .br (.and (.eq (.var "m11") (.lit 1)) (.eq (.var "klen") (.lit 7))) 356,   -- 353
      .assign "kid" (.lit 11),   -- 354
      .jmp 381,   -- 355
      .br (.and (.eq (.var "m12") (.lit 1)) (.eq (.var "klen") (.lit 8))) 359,   -- 356
      .assign "kid" (.lit 12),   -- 357
      .jmp 381,   -- 358
      .br (.and (.eq (.var "m13") (.lit 1)) (.eq (.var "klen") (.lit 4))) 362,   -- 359
      .assign "kid" (.lit 13),   -- 360
      .jmp 381,   -- 361
      .br (.and (.eq (.var "m14") (.lit 1)) (.eq (.var "klen") (.lit 2))) 365,   -- 362
      .assign "kid" (.lit 14),   -- 363
      .jmp 381,   -- 364
      .br (.and (.eq (.var "m15") (.lit 1)) (.eq (.var "klen") (.lit 4))) 368,   -- 365
      .assign "kid" (.lit 15),   -- 366
      .jmp 381,   -- 367
      .br (.and (.eq (.var "m16") (.lit 1)) (.eq (.var "klen") (.lit 5))) 371,   -- 368
      .assign "kid" (.lit 16),   -- 369
      .jmp 381,   -- 370
      .br (.and (.eq (.var "m17") (.lit 1)) (.eq (.var "klen") (.lit 10))) 374,   -- 371
      .assign "kid" (.lit 17),   -- 372
      .jmp 381,   -- 373
      .br (.and (.eq (.var "m18") (.lit 1)) (.eq (.var "klen") (.lit 6))) 377,   -- 374
      .assign "kid" (.lit 18),   -- 375
      .jmp 381,   -- 376
      .br (.and (.eq (.var "m19") (.lit 1)) (.eq (.var "klen") (.lit 2))) 380,   -- 377
      .assign "kid" (.lit 19),   -- 378
      .jmp 381,   -- 379
      .assign "kid" (.lit 99),   -- 380
      .assign "st" (.lit 1),   -- 381
      .jmp 444,   -- 382
      .br (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 115)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 361))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 634))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 869))) 385,   -- 383
      .jmp 386,   -- 384
      .assign "m0" (.lit 0),   -- 385
      .br (.or (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 370))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 607))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 866))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1132))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1391))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1635))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1899))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2163))) 388,   -- 386
      .jmp 389,   -- 387
      .assign "m1" (.lit 0),   -- 388
      .br (.or (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 370))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 607))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 873))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1134))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1391))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1636))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1893))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2163))) 391,   -- 389
      .jmp 392,   -- 390
      .assign "m2" (.lit 0),   -- 391
      .br (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 109)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 612))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 869))) 394,   -- 392
      .jmp 395,   -- 393
      .assign "m3" (.lit 0),   -- 394
      .br (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 117)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 361))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 612))) 397,   -- 395
      .jmp 398,   -- 396
      .assign "m4" (.lit 0),   -- 397
      .br (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 103)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 361))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 612))) 400,   -- 398
      .jmp 401,   -- 399
      .assign "m5" (.lit 0),   -- 400
      .br (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 104)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 373))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 615))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 869))) 403,   -- 401
      .jmp 404,   -- 402
      .assign "m6" (.lit 0),   -- 403
      .br (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 105)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 366))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 623))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 868))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1125))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1331))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1586))) 406,   -- 404
      .jmp 407,   -- 405
      .assign "m7" (.lit 0),   -- 406
      .br (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 105)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 366))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 623))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 868))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1125))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1334))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1588))) 409,   -- 407
      .jmp 410,   -- 408
      .assign "m8" (.lit 0),   -- 409
      .br (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 627))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 887))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1121))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1392))) 412,   -- 410
      .jmp 413,   -- 411
      .assign "m9" (.lit 0),   -- 412
      .br (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 115)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 629))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 882))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1123))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1381))) 415,   -- 413
      .jmp 416,   -- 414
      .assign "m10" (.lit 0),   -- 415
      .br (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 100)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 361))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 626))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 883))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1145))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1390))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1635))) 418,   -- 416
      .jmp 419,   -- 417
      .assign "m11" (.lit 0),   -- 418
      .br (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 108)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 353))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 634))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 889))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1140))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1385))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1645))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1893))) 421,   -- 419
      .jmp 422,   -- 420
      .assign "m12" (.lit 0),   -- 421
      .br (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 109)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 353))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 622))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 868))) 424,   -- 422
      .jmp 425,   -- 423
      .assign "m13" (.lit 0),   -- 424
      .br (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 114)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) 427,   -- 425
      .jmp 428,   -- 426
      .assign "m14" (.lit 0),   -- 427
      .br (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 115)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 377))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 622))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 867))) 430,   -- 428
      .jmp 431,   -- 429
      .assign "m15" (.lit 0),   -- 430
      .br (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 97)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 371))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 633))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 878))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1123))) 433,   -- 431
      .jmp 434,   -- 432
      .assign "m16" (.lit 0),   -- 433
      .br (.or (.or (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 620))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 865))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1146))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1401))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1652))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1897))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2157))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2405))) 436,   -- 434
      .jmp 437,   -- 435
      .assign "m17" (.lit 0),   -- 436
      .br (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 621))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 865))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1134))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1380))) 439,   -- 437
      .jmp 440,   -- 438
      .assign "m18" (.lit 0),   -- 439
      .br (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 114)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 375))) 442,   -- 440
      .jmp 443,   -- 441
      .assign "m19" (.lit 0),   -- 442
      .assign "klen" (.add (.var "klen") (.lit 1)),   -- 443
      .jmp 813,   -- 444
      .assign "d" (.lit 99),   -- 445
      .br (.and (.lt (.lit 47) (.var "b")) (.lt (.var "b") (.lit 58))) 449,   -- 446
      .assign "d" (.sub (.var "b") (.lit 48)),   -- 447
      .jmp 449,   -- 448
      .br (.and (.lt (.lit 96) (.var "b")) (.lt (.var "b") (.lit 103))) 452,   -- 449
      .assign "d" (.sub (.var "b") (.lit 87)),   -- 450
      .jmp 452,   -- 451
      .br (.and (.lt (.lit 64) (.var "b")) (.lt (.var "b") (.lit 71))) 455,   -- 452
      .assign "d" (.sub (.var "b") (.lit 55)),   -- 453
      .jmp 455,   -- 454
      .br (.or (.or (.or (.or (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 357))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 630))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 869))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1138))) 457,   -- 455
      .jmp 458,   -- 456
      .assign "h0" (.lit 0),   -- 457
      .br (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 97)) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 364))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 631))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 865))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1145))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1395))) 460,   -- 458
      .jmp 461,   -- 459
      .assign "h1" (.lit 0),   -- 460
      .br (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 119)) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 361))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 628))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 872))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1129))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1390))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1631))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1907))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 2153))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 2426))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 2661))) 463,   -- 461
      .jmp 464,   -- 462
      .assign "h2" (.lit 0),   -- 463
      .br (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 97)) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 356))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 630))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 873))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1139))) (.eq (.add (.mul (.var "vlen") (.lit 256)) (.var "b")) (.lit 1381))) 466,   -- 464
      .jmp 467,   -- 465
      .assign "h3" (.lit 0),   -- 466
      .br (.eq (.var "vbad") (.lit 0)) 523,   -- 467
      .assign "go" (.lit 1),   -- 468
      .br (.eq (.var "vph") (.lit 0)) 475,   -- 469
      .assign "vph" (.lit 1),   -- 470
      .br (.eq (.var "b") (.sym "'+'" 43)) 474,   -- 471
      .assign "go" (.lit 0),   -- 472
      .jmp 474,   -- 473
      .jmp 475,   -- 474
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 1))) 488,   -- 475
      .br (.eq (.var "kid") (.lit 3)) 480,   -- 476
      .assign "base" (.lit 8),   -- 477
      .assign "vph" (.lit 3),   -- 478
      .jmp 487,   -- 479
      .br (.eq (.var "b") (.sym "'0'" 48)) 485,   -- 480
      .assign "vph" (.lit 2),   -- 481
      .assign "nd" (.lit 1),   -- 482
      .assign "go" (.lit 0),   -- 483
      .jmp 487,   -- 484
      .assign "base" (.lit 10),   -- 485
      .assign "vph" (.lit 3),   -- 486
      .jmp 509,   -- 487
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 2))) 496,   -- 488
      .br (.or (.eq (.var "b") (.sym "'x'" 120)) (.eq (.var "b") (.sym "'X'" 88))) 493,   -- 489
      .assign "vph" (.lit 4),   -- 490
      .assign "go" (.lit 0),   -- 491
      .jmp 495,   -- 492
      .assign "base" (.lit 8),   -- 493
      .assign "vph" (.lit 3),   -- 494
      .jmp 509,   -- 495
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 4))) 505,   -- 496
      .br (.lt (.var "d") (.lit 16)) 502,   -- 497
      .assign "base" (.lit 16),   -- 498
      .assign "nd" (.lit 0),   -- 499
      .assign "vph" (.lit 3),   -- 500
      .jmp 504,   -- 501
      .assign "vbad" (.lit 1),   -- 502
      .assign "go" (.lit 0),   -- 503
      .jmp 509,   -- 504
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 5))) 509,   -- 505
      .assign "vbad" (.lit 1),   -- 506
      .assign "go" (.lit 0),   -- 507
      .jmp 509,   -- 508
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 3))) 522,   -- 509
      .br (.lt (.var "d") (.var "base")) 517,   -- 510
      .assign "val" (.add (.mul (.var "val") (.var "base")) (.var "d")),   -- 511
      .assign "nd" (.add (.var "nd") (.lit 1)),   -- 512
      .br (.lt (.sym "UINT32_MAX" 4294967295) (.var "val")) 516,   -- 513
      .assign "vbad" (.lit 1),   -- 514
      .jmp 516,   -- 515
      .jmp 521,   -- 516
      .br (.and (.eq (.var "b") (.sym "'\\n'" 10)) (.lt (.lit 0) (.var "nd"))) 520,   -- 517
      .assign "vph" (.lit 5),   -- 518
      .jmp 521,   -- 519
      .assign "vbad" (.lit 1),   -- 520
      .jmp 522,   -- 521
      .jmp 523,   -- 522
      .br (.eq (.var "mbad") (.lit 0)) 812,   -- 523
      .br (.eq (.var "mph") (.lit 0)) 616,   -- 524
      .br (.eq (.var "b") (.sym "'0'" 48)) 529,   -- 525
      .assign "mph" (.lit 1),   -- 526
      .assign "mb" (.lit 8),   -- 527
      .jmp 615,   -- 528
      .br (.lt (.var "d") (.lit 10)) 534,   -- 529
      .assign "mb" (.lit 10),   -- 530
      .assign "mval" (.var "d"),   -- 531
      .assign "mph" (.lit 3),   -- 532
      .jmp 615,   -- 533
      .assign "sh" (.lit 0),   -- 534
      .br (.eq (.var "b") (.sym "'K'" 75)) 538,   -- 535
      .assign "sh" (.lit 1),   -- 536
      .jmp 538,   -- 537
      .br (.eq (.var "b") (.sym "'M'" 77)) 541,   -- 538
      .assign "sh" (.lit 2),   -- 539
      .jmp 541,   -- 540
      .br (.eq (.var "b") (.sym "'G'" 71)) 544,   -- 541
      .assign "sh" (.lit 3),   -- 542
      .jmp 544,   -- 543
      .br (.eq (.var "b") (.sym "'T'" 84)) 547,   -- 544
      .assign "sh" (.lit 4),   -- 545
      .jmp 547,   -- 546
      .br (.eq (.var "b") (.sym "'P'" 80)) 550,   -- 547
      .assign "sh" (.lit 5),   -- 548
      .jmp 550,   -- 549
      .br (.eq (.var "b") (.sym "'E'" 69)) 553,   -- 550
      .assign "sh" (.lit 6),   -- 551
      .jmp 553,   -- 552
      .br (.eq (.var "b") (.sym "'k'" 107)) 556,   -- 553
      .assign "sh" (.lit 1),   -- 554
      .jmp 556,   -- 555
      .br (.eq (.var "b") (.sym "'m'" 109)) 559,   -- 556
      .assign "sh" (.lit 2),   -- 557
      .jmp 559,   -- 558
      .br (.eq (.var "b") (.sym "'g'" 103)) 562,   -- 559
      .assign "sh" (.lit 3),   -- 560
      .jmp 562,   -- 561
      .br (.eq (.var "b") (.sym "'t'" 116)) 565,   -- 562
      .assign "sh" (.lit 4),   -- 563
      .jmp 565,   -- 564
      .br (.eq (.var "b") (.sym "'p'" 112)) 568,   -- 565
      .assign "sh" (.lit 5),   -- 566
      .jmp 568,   -- 567
      .br (.eq (.var "b") (.sym "'e'" 101)) 571,   -- 568
      .assign "sh" (.lit 6),   -- 569
      .jmp 571,   -- 570
      .br (.lt (.lit 0) (.var "sh")) 610,   -- 571
      .br (.and (.lt (.lit 0) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 578,   -- 572
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 573
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 577,   -- 574
      .assign "mbad" (.lit 1),   -- 575
      .jmp 577,   -- 576
      .jmp 578,   -- 577
      .br (.and (.lt (.lit 1) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 584,   -- 578
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 579
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 583,   -- 580
      .assign "mbad" (.lit 1),   -- 581
      .jmp 583,   -- 582
      .jmp 584,   -- 583
      .br (.and (.lt (.lit 2) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 590,   -- 584
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 585
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 589,   -- 586
      .assign "mbad" (.lit 1),   -- 587
      .jmp 589,   -- 588
      .jmp 590,   -- 589
      .br (.and (.lt (.lit 3) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 596,   -- 590
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 591
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 595,   -- 592
      .assign "mbad" (.lit 1),   -- 593
      .jmp 595,   -- 594
      .jmp 596,   -- 595
      .br (.and (.lt (.lit 4) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 602,   -- 596
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 597
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 601,   -- 598
      .assign "mbad" (.lit 1),   -- 599
      .jmp 601,   -- 600
      .jmp 602,   -- 601
      .br (.and (.lt (.lit 5) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 608,   -- 602
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 603
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 607,   -- 604
      .assign "mbad" (.lit 1),   -- 605
      .jmp 607,   -- 606
      .jmp 608,   -- 607
      .assign "mph" (.lit 4),   -- 608
      .jmp 615,   -- 609
      .br (.eq (.var "b") (.sym "'%'" 37)) 614,   -- 610
      .assign "mpct" (.lit 1),   -- 611
      .assign "mph" (.lit 5),   -- 612
      .jmp 615,   -- 613
      .assign "mbad" (.lit 1),   -- 614
      .jmp 811,   -- 615
      .br (.eq (.var "mph") (.lit 1)) 706,   -- 616
      .br (.or (.eq (.var "b") (.sym "'x'" 120)) (.eq (.var "b") (.sym "'X'" 88))) 620,   -- 617
      .assign "mph" (.lit 2),   -- 618
      .jmp 705,   -- 619
      .br (.lt (.var "d") (.lit 8)) 624,   -- 620
      .assign "mval" (.var "d"),   -- 621
      .assign "mph" (.lit 3),   -- 622
      .jmp 705,   -- 623
      .assign "sh" (.lit 0),   -- 624
      .br (.eq (.var "b") (.sym "'K'" 75)) 628,   -- 625
      .assign "sh" (.lit 1),   -- 626
      .jmp 628,   -- 627
      .br (.eq (.var "b") (.sym "'M'" 77)) 631,   -- 628
      .assign "sh" (.lit 2),   -- 629
      .jmp 631,   -- 630
      .br (.eq (.var "b") (.sym "'G'" 71)) 634,   -- 631
      .assign "sh" (.lit 3),   -- 632
      .jmp 634,   -- 633
      .br (.eq (.var "b") (.sym "'T'" 84)) 637,   -- 634
      .assign "sh" (.lit 4),   -- 635
      .jmp 637,   -- 636
      .br (.eq (.var "b") (.sym "'P'" 80)) 640,   -- 637
      .assign "sh" (.lit 5),   -- 638
      .jmp 640,   -- 639
      .br (.eq (.var "b") (.sym "'E'" 69)) 643,   -- 640
      .assign "sh" (.lit 6),   -- 641
      .jmp 643,   -- 642
      .br (.eq (.var "b") (.sym "'k'" 107)) 646,   -- 643
      .assign "sh" (.lit 1),   -- 644
      .jmp 646,   -- 645
      .br (.eq (.var "b") (.sym "'m'" 109)) 649,   -- 646
      .assign "sh" (.lit 2),   -- 647
      .jmp 649,   -- 648
      .br (.eq (.var "b") (.sym "'g'" 103)) 652,   -- 649
      .assign "sh" (.lit 3),   -- 650
      .jmp 652,   -- 651
      .br (.eq (.var "b") (.sym "'t'" 116)) 655,   -- 652
      .assign "sh" (.lit 4),   -- 653
      .jmp 655,   -- 654
      .br (.eq (.var "b") (.sym "'p'" 112)) 658,   -- 655
      .assign "sh" (.lit 5),   -- 656
      .jmp 658,   -- 657
      .br (.eq (.var "b") (.sym "'e'" 101)) 661,   -- 658
      .assign "sh" (.lit 6),   -- 659
      .jmp 661,   -- 660
      .br (.lt (.lit 0) (.var "sh")) 700,   -- 661
      .br (.and (.lt (.lit 0) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 668,   -- 662
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 663
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 667,   -- 664
      .assign "mbad" (.lit 1),   -- 665
      .jmp 667,   -- 666
      .jmp 668,   -- 667
      .br (.and (.lt (.lit 1) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 674,   -- 668
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 669
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 673,   -- 670
      .assign "mbad" (.lit 1),   -- 671
      .jmp 673,   -- 672
      .jmp 674,   -- 673
      .br (.and (.lt (.lit 2) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 680,   -- 674
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 675
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 679,   -- 676
      .assign "mbad" (.lit 1),   -- 677
      .jmp 679,   -- 678
      .jmp 680,   -- 679
      .br (.and (.lt (.lit 3) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 686,   -- 680
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 681
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 685,   -- 682
      .assign "mbad" (.lit 1),   -- 683
      .jmp 685,   -- 684
      .jmp 686,   -- 685
      .br (.and (.lt (.lit 4) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 692,   -- 686
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 687
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 691,   -- 688
      .assign "mbad" (.lit 1),   -- 689
      .jmp 691,   -- 690
      .jmp 692,   -- 691
      .br (.and (.lt (.lit 5) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 698,   -- 692
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 693
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 697,   -- 694
      .assign "mbad" (.lit 1),   -- 695
      .jmp 697,   -- 696
      .jmp 698,   -- 697
      .assign "mph" (.lit 4),   -- 698
      .jmp 705,   -- 699
      .br (.eq (.var "b") (.sym "'%'" 37)) 704,   -- 700
      .assign "mpct" (.lit 1),   -- 701
      .assign "mph" (.lit 5),   -- 702
      .jmp 705,   -- 703
      .assign "mbad" (.lit 1),   -- 704
      .jmp 811,   -- 705
      .br (.eq (.var "mph") (.lit 2)) 714,   -- 706
      .br (.lt (.var "d") (.lit 16)) 712,   -- 707
      .assign "mb" (.lit 16),   -- 708
      .assign "mval" (.var "d"),   -- 709
      .assign "mph" (.lit 3),   -- 710
      .jmp 713,   -- 711
      .assign "mbad" (.lit 1),   -- 712
      .jmp 811,   -- 713
      .br (.eq (.var "mph") (.lit 3)) 803,   -- 714
      .br (.lt (.var "d") (.var "mb")) 721,   -- 715
      .assign "mval" (.add (.mul (.var "mval") (.var "mb")) (.var "d")),   -- 716
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 720,   -- 717
      .assign "mbad" (.lit 1),   -- 718
      .jmp 720,   -- 719
      .jmp 802,   -- 720
      .assign "sh" (.lit 0),   -- 721
      .br (.eq (.var "b") (.sym "'K'" 75)) 725,   -- 722
      .assign "sh" (.lit 1),   -- 723
      .jmp 725,   -- 724
      .br (.eq (.var "b") (.sym "'M'" 77)) 728,   -- 725
      .assign "sh" (.lit 2),   -- 726
      .jmp 728,   -- 727
      .br (.eq (.var "b") (.sym "'G'" 71)) 731,   -- 728
      .assign "sh" (.lit 3),   -- 729
      .jmp 731,   -- 730
      .br (.eq (.var "b") (.sym "'T'" 84)) 734,   -- 731
      .assign "sh" (.lit 4),   -- 732
      .jmp 734,   -- 733
      .br (.eq (.var "b") (.sym "'P'" 80)) 737,   -- 734
      .assign "sh" (.lit 5),   -- 735
      .jmp 737,   -- 736
      .br (.eq (.var "b") (.sym "'E'" 69)) 740,   -- 737
      .assign "sh" (.lit 6),   -- 738
      .jmp 740,   -- 739
      .br (.eq (.var "b") (.sym "'k'" 107)) 743,   -- 740
      .assign "sh" (.lit 1),   -- 741
      .jmp 743,   -- 742
      .br (.eq (.var "b") (.sym "'m'" 109)) 746,   -- 743
      .assign "sh" (.lit 2),   -- 744
      .jmp 746,   -- 745
      .br (.eq (.var "b") (.sym "'g'" 103)) 749,   -- 746
      .assign "sh" (.lit 3),   -- 747
      .jmp 749,   -- 748
      .br (.eq (.var "b") (.sym "'t'" 116)) 752,   -- 749
      .assign "sh" (.lit 4),   -- 750
      .jmp 752,   -- 751
      .br (.eq (.var "b") (.sym "'p'" 112)) 755,   -- 752
      .assign "sh" (.lit 5),   -- 753
      .jmp 755,   -- 754
      .br (.eq (.var "b") (.sym "'e'" 101)) 758,   -- 755
      .assign "sh" (.lit 6),   -- 756
      .jmp 758,   -- 757
      .br (.lt (.lit 0) (.var "sh")) 797,   -- 758
      .br (.and (.lt (.lit 0) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 765,   -- 759
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 760
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 764,   -- 761
      .assign "mbad" (.lit 1),   -- 762
      .jmp 764,   -- 763
      .jmp 765,   -- 764
      .br (.and (.lt (.lit 1) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 771,   -- 765
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 766
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 770,   -- 767
      .assign "mbad" (.lit 1),   -- 768
      .jmp 770,   -- 769
      .jmp 771,   -- 770
      .br (.and (.lt (.lit 2) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 777,   -- 771
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 772
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 776,   -- 773
      .assign "mbad" (.lit 1),   -- 774
      .jmp 776,   -- 775
      .jmp 777,   -- 776
      .br (.and (.lt (.lit 3) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 783,   -- 777
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 778
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 782,   -- 779
      .assign "mbad" (.lit 1),   -- 780
      .jmp 782,   -- 781
      .jmp 783,   -- 782
      .br (.and (.lt (.lit 4) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 789,   -- 783
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 784
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 788,   -- 785
      .assign "mbad" (.lit 1),   -- 786
      .jmp 788,   -- 787
      .jmp 789,   -- 788
      .br (.and (.lt (.lit 5) (.var "sh")) (.eq (.var "mbad") (.lit 0))) 795,   -- 789
      .assign "mval" (.mul (.var "mval") (.lit 1024)),   -- 790
      .br (.lt (.sym "TMPFS_OPT_MAX" 4503599627370496) (.var "mval")) 794,   -- 791
      .assign "mbad" (.lit 1),   -- 792
      .jmp 794,   -- 793
      .jmp 795,   -- 794
      .assign "mph" (.lit 4),   -- 795
      .jmp 802,   -- 796
      .br (.eq (.var "b") (.sym "'%'" 37)) 801,   -- 797
      .assign "mpct" (.lit 1),   -- 798
      .assign "mph" (.lit 5),   -- 799
      .jmp 802,   -- 800
      .assign "mbad" (.lit 1),   -- 801
      .jmp 811,   -- 802
      .br (.eq (.var "mph") (.lit 4)) 810,   -- 803
      .br (.eq (.var "b") (.sym "'%'" 37)) 808,   -- 804
      .assign "mpct" (.lit 1),   -- 805
      .assign "mph" (.lit 5),   -- 806
      .jmp 809,   -- 807
      .assign "mbad" (.lit 1),   -- 808
      .jmp 811,   -- 809
      .assign "mbad" (.lit 1),   -- 810
      .jmp 812,   -- 811
      .assign "vlen" (.add (.var "vlen") (.lit 1)),   -- 812
      .assign "i" (.add (.var "i") (.lit 1)),   -- 813
      .jmp 59,   -- 814
      .store (Ref.at "o_bk" (.var "o")) (.var "bk"),   -- 815
      .store (Ref.at "o_bv" (.var "o")) (.var "bv"),   -- 816
      .store (Ref.at "o_ino" (.var "o")) (.var "ino"),   -- 817
      .store (Ref.at "o_ino_set" (.var "o")) (.var "ino_set"),   -- 818
      .store (Ref.at "o_mode" (.var "o")) (.var "mode"),   -- 819
      .store (Ref.at "o_mode_set" (.var "o")) (.var "mode_set"),   -- 820
      .store (Ref.at "o_uid" (.var "o")) (.var "uid"),   -- 821
      .store (Ref.at "o_uid_set" (.var "o")) (.var "uid_set"),   -- 822
      .store (Ref.at "o_gid" (.var "o")) (.var "gid"),   -- 823
      .store (Ref.at "o_gid_set" (.var "o")) (.var "gid_set"),   -- 824
      .store (Ref.at "o_nsrc" (.var "o")) (.var "nsrc")   -- 825
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

/-! ## The listing's shape -/

def loopH : Nat := 59
def loopJ : Nat := 813
def progN : Nat := 826
/-- The loop's instructions a byte, and the rest (the prelude's 59
and the stores' 12). -/
def optsW : Nat := 756
def optsC : Nat := 71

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
   | some x => (x != "i" && x != "s" && x != "len") || p == 58 || p == loopJ
   | none => true) &&
  (!loadsByte ins || p == 61) &&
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
theorem at58 : progL[58]? = some (.assign "i" (.lit 0)) := by decide
set_option maxRecDepth 100000 in
theorem at59 : progL[59]? =
    some (.br (.and (.lt (.var "i") (.add (.var "len") (.lit 1))) (.eq (.var "err") (.lit 0))) 815) := by decide
set_option maxRecDepth 100000 in
theorem at60 : progL[60]? = some (.br (.lt (.var "i") (.var "len")) 63) := by decide
set_option maxRecDepth 100000 in
theorem at61 : progL[61]? = some (.load "b" (Ref.at "pbyte" (.add (.var "s") (.var "i")))) := by decide
set_option maxRecDepth 100000 in
theorem at813 : progL[813]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by decide
set_option maxRecDepth 100000 in
theorem at814 : progL[814]? = some (.jmp 59) := by decide

/-! ## The invariant and the measure -/

/-- With `s0` and `len0` the string's address and length. -/
def Inv (s0 n0 : Nat) (c : Cpu) : Prop :=
  c.l "s" = s0 ∧ c.l "len" = n0 ∧ c.pc ≤ progN ∧
  (loopH ≤ c.pc → c.pc ≤ loopJ + 1 → c.l "i" ≤ n0 + 1) ∧
  (loopH < c.pc → c.pc ≤ loopJ → c.l "i" ≤ n0) ∧
  (c.pc = 61 → c.l "i" < n0)

/-- The instructions left, at most. -/
def mu (n0 : Nat) (c : Cpu) : Nat :=
  if c.pc < loopH then (n0 + 2) * optsW + 12 + (loopH - c.pc)
  else if c.pc ≤ loopJ then (n0 + 1 - c.l "i") * optsW + (loopJ + 2 - c.pc) + 12
  else if c.pc = loopJ + 1 then (n0 + 1 - c.l "i") * optsW + optsW + 1 + 12
  else progN - c.pc

def Inside (s0 n0 : Nat) (t : List Nat) : Prop := ∀ b, b ∈ t → s0 ≤ b ∧ b < s0 + n0

/-- A move forward that stays in its part, writing none of `s`,
`len`, `i` and landing on no read: `Inv` stays and `mu` goes down. -/
theorem fwd_good {s0 n0 : Nat} {c c' : Cpu} (hI : Inv s0 n0 c)
    (hs : c'.l "s" = c.l "s") (hn : c'.l "len" = c.l "len") (hi : c'.l "i" = c.l "i")
    (hlt : c.pc < c'.pc) (hle : c'.pc ≤ progN) (hpre : c.pc < loopH → c'.pc < loopH)
    (hbody : loopH ≤ c.pc → c.pc ≤ loopJ → c'.pc ≤ loopJ) (hx : c.pc ≠ loopH) (h61 : c'.pc ≠ 61) :
    Inv s0 n0 c' ∧ mu n0 c' < mu n0 c := by
  obtain ⟨a, b, _, d, e, _⟩ := hI
  simp only [Inv, mu, loopH, loopJ, progN, optsW] at *
  refine ⟨⟨by rw [hs, a], by rw [hn, b], hle, fun h h' => ?_, fun h h' => ?_, fun h => absurd h h61⟩, ?_⟩
  · rw [hi]; by_cases hc : c.pc < 59
    · have := hpre hc; omega
    · exact d (by omega) (by have := hbody (by omega); omega)
  · rw [hi]; by_cases hc : c.pc < 59
    · have := hpre hc; omega
    · exact e (by omega) (by have := hbody (by omega); omega)
  · rw [hi]
    by_cases hc : c.pc < 59
    · have h' := hpre hc
      simp only [hc, h', ↓reduceIte]; omega
    · by_cases hc2 : c.pc ≤ 813
      · have h3 := hbody (by omega) hc2
        have h4 := e (by omega) hc2
        have h5 : ¬ c'.pc < 59 := by omega
        simp only [hc, hc2, h3, h5, ↓reduceIte]; omega
      · have h5 : ¬ c'.pc < 59 := by omega
        have h6 : ¬ c'.pc ≤ 813 := by omega
        have h7 : ¬ c'.pc = 814 := by omega
        by_cases h8 : c.pc = 814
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
  by_cases e58 : c.pc = 58
  · have := ins_eq hins (e58 ▸ at58); subst this
    simp only [execInstr, rd, List.append_nil]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  by_cases e59 : c.pc = 59
  · have := ins_eq hins (e59 ▸ at59); subst this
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
  by_cases e60 : c.pc = 60
  · have := ins_eq hins (e60 ▸ at60); subst this
    have hi := h2 (by omega) (by omega)
    simp only [execInstr, rd, List.append_nil]
    by_cases hc : c.l "i" < c.l "len"
    · have hc' : Cond.eval c (.lt (.var "i") (.var "len")) = true := by simp [Cond.eval, Expr.eval, hc]
      simp only [hc', ite_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
    · have hc' : Cond.eval c (.lt (.var "i") (.var "len")) = false := by simp [Cond.eval, Expr.eval, hc]
      simp only [hc']
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  by_cases e61 : c.pc = 61
  · have := ins_eq hins (e61 ▸ at61); subst this
    have hi := h3 e61
    have hi2 := h2 (by omega) (by omega)
    simp only [execInstr]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    any_goals fin
    intro b hb
    simp only [rd, Ref.at_name, ite_true, Ref.eval_at, Expr.eval, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hb
    · exact ht b hb
    · rw [hb, hs]; omega
  by_cases e813 : c.pc = 813
  · have := ins_eq hins (e813 ▸ at813); subst this
    have hi := h2 (by omega) (by omega)
    simp only [execInstr, rd, List.append_nil]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  by_cases e814 : c.pc = 814
  · have := ins_eq hins (e814 ▸ at814); subst this
    have hi := h1 (by omega) (by omega)
    simp only [execInstr, rd, List.append_nil]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  -- Every other instruction: forward, in its part, writing no `i`, `s` or `len`, reading no byte.
  have hfwd : ∀ tg, fwd c.pc tg = true → c.pc < tg ∧ (c.pc < loopH → tg < loopH) ∧
      (loopH ≤ c.pc → c.pc ≤ loopJ → tg ≤ loopJ) ∧ tg ≤ progN := by
    intro tg h
    simp only [fwd, Bool.and_eq_true, decide_eq_true_eq, loopH, loopJ, progN] at h ⊢
    obtain ⟨a, b⟩ := h
    by_cases p1 : c.pc < 59
    · simp only [p1, ↓reduceIte] at b
      have := of_decide_eq_true b
      exact ⟨a, fun _ => this, fun h _ => absurd h (by omega), by omega⟩
    · by_cases p2 : c.pc ≤ 813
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
    simp [ok, basic, writes, loadsByte, target, e58, e813, loopJ] at hok
    simp only [execInstr, rd, List.append_nil]
    exact go _ (by simp [upd_apply, Ne.symm hok.1.2]) (by simp [upd_apply, Ne.symm hok.2])
      (by simp [upd_apply, Ne.symm hok.1.1]) seq
  | load x r =>
    simp [ok, basic, writes, loadsByte, target, e58, e813, e61, loopJ] at hok
    have hr : rd c (.load x r) = [] := by simp [rd, hok.2]
    simp only [execInstr, hr, List.append_nil]
    exact go _ (by simp [upd_apply, Ne.symm hok.1.1.2]) (by simp [upd_apply, Ne.symm hok.1.2])
      (by simp [upd_apply, Ne.symm hok.1.1.1]) seq
  | store r e =>
    simp only [execInstr, rd, List.append_nil]
    exact go _ rfl rfl rfl seq
  | br cond tg =>
    simp [ok, basic, writes, loadsByte, target, e59, e814, loopH, loopJ] at hok
    have hf := hfwd tg hok
    simp only [execInstr, rd, List.append_nil]
    cases Cond.eval c cond
    · exact go { c with pc := tg } rfl rfl rfl hf
    · exact go { c with pc := c.pc + 1 } rfl rfl rfl seq
  | jmp tg =>
    simp [ok, basic, writes, loadsByte, target, e59, e814, loopH, loopJ] at hok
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
  by_cases a : c.pc < 59
  · simp only [a, ↓reduceIte]; omega
  · by_cases b : c.pc ≤ 813
    · simp only [a, b, ↓reduceIte]; omega
    · by_cases d : c.pc = 813 + 1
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
