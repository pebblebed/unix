-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fuse_opts
import files.path_run

/-!
# files/fuse_opts_run.lean

The theorems of files/fuse_opts.lean's `fuse_opts_parse`, of one CPU
running it alone from its first instruction (files/path_run.lean's
`run`: the instructions of model/Sem.lean one after another, the
addresses of the string's bytes loaded kept as a trace). The program
writes nothing another CPU reads and reads nothing another CPU
writes but the string, which is the calling thread's own (its
scratch area: files/mountcall.c), so alone is how it runs.

* `opts_inside`: every byte read is at `s + i` with `i < len`: none
  before the string, none at or past `s + len`. So the string needs
  no NUL, and a length that is the string's own keeps every read
  inside the buffer the caller named.
* `opts_ends`: the run is over (the pc past the last instruction)
  within `(len + 2) * optsW + optsC` instructions: the loop takes at
  most `optsW` (381) a byte and one more round for the comma past the
  end, the rest `optsC` (62). With the dispatcher's bound on the
  string (SCRATCH_LEN, 512 bytes with its NUL) that is a constant.

How. The listing (`prog_eq`) has one loop: its test at `loopH` (48),
the byte read at 50 only while `i < len` (49's test), `i` counted
up at `loopJ` (427) and the jump back at 428; before it, assignments
only, the last `i = 0` (47); after it, the stores of the results
(429 to 441). `table`, decided over every pc, says of each
instruction what the argument needs: only those five kinds of
instruction; none but 47 and 427 writes `i`, and none writes `s` or
`len`; none but 50 reads a byte; every branch and jump other than
the loop's two goes forward and stays in its part. From it
(`step_good`), at every step: `Inv` (`i ≤ len + 1` in the loop, `i ≤
len` inside its body, `i < len` at the read) holds, the trace grows
by at most the byte at `s + i`, and `mu`, the instructions left by
the count above, goes down.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.FuseOpts
open Model Files.Path

def prog : List Instr := compile parseS 0

set_option maxRecDepth 16000 in
def progL : List Instr :=
    [
      .assign "err" (.lit 0),   -- 0
      .assign "fd" (.lit 0),   -- 1
      .assign "fd_set" (.lit 0),   -- 2
      .assign "rmode" (.lit 0),   -- 3
      .assign "rmode_set" (.lit 0),   -- 4
      .assign "uid" (.lit 0),   -- 5
      .assign "uid_set" (.lit 0),   -- 6
      .assign "gid" (.lit 0),   -- 7
      .assign "gid_set" (.lit 0),   -- 8
      .assign "mread" (.lit 0),   -- 9
      .assign "dperm" (.lit 0),   -- 10
      .assign "aother" (.lit 0),   -- 11
      .assign "nsub" (.var "sub0"),   -- 12
      .assign "nsrc" (.var "src0"),   -- 13
      .assign "b" (.lit 0),   -- 14
      .assign "d" (.lit 0),   -- 15
      .assign "go" (.lit 0),   -- 16
      .assign "ok" (.lit 0),   -- 17
      .assign "ft" (.lit 0),   -- 18
      .assign "st" (.lit 0),   -- 19
      .assign "klen" (.lit 0),   -- 20
      .assign "m0" (.lit 1),   -- 21
      .assign "m1" (.lit 1),   -- 22
      .assign "m2" (.lit 1),   -- 23
      .assign "m3" (.lit 1),   -- 24
      .assign "m4" (.lit 1),   -- 25
      .assign "m5" (.lit 1),   -- 26
      .assign "m6" (.lit 1),   -- 27
      .assign "m7" (.lit 1),   -- 28
      .assign "m8" (.lit 1),   -- 29
      .assign "m9" (.lit 1),   -- 30
      .assign "m10" (.lit 1),   -- 31
      .assign "m11" (.lit 1),   -- 32
      .assign "m12" (.lit 1),   -- 33
      .assign "m13" (.lit 1),   -- 34
      .assign "m14" (.lit 1),   -- 35
      .assign "m15" (.lit 1),   -- 36
      .assign "m16" (.lit 1),   -- 37
      .assign "m17" (.lit 1),   -- 38
      .assign "m18" (.lit 1),   -- 39
      .assign "kid" (.lit 99),   -- 40
      .assign "vph" (.lit 0),   -- 41
      .assign "base" (.lit 0),   -- 42
      .assign "val" (.lit 0),   -- 43
      .assign "nd" (.lit 0),   -- 44
      .assign "vbad" (.lit 0),   -- 45
      .assign "vlen" (.lit 0),   -- 46
      .assign "i" (.lit 0),   -- 47
      .br (.and (.lt (.var "i") (.add (.var "len") (.lit 1))) (.eq (.var "err") (.lit 0))) 429,   -- 48
      .br (.lt (.var "i") (.var "len")) 52,   -- 49
      .load "b" (Ref.at "pbyte" (.add (.var "s") (.var "i"))),   -- 50
      .jmp 53,   -- 51
      .assign "b" (.sym "','" 44),   -- 52
      .br (.eq (.var "b") (.sym "','" 44)) 239,   -- 53
      .br (.eq (.var "klen") (.lit 0)) 56,   -- 54
      .jmp 210,   -- 55
      .br (.eq (.var "st") (.lit 0)) 116,   -- 56
      .br (.and (.eq (.var "m0") (.lit 1)) (.eq (.var "klen") (.lit 2))) 60,   -- 57
      .assign "kid" (.lit 0),   -- 58
      .jmp 115,   -- 59
      .br (.and (.eq (.var "m1") (.lit 1)) (.eq (.var "klen") (.lit 8))) 63,   -- 60
      .assign "kid" (.lit 1),   -- 61
      .jmp 115,   -- 62
      .br (.and (.eq (.var "m2") (.lit 1)) (.eq (.var "klen") (.lit 7))) 66,   -- 63
      .assign "kid" (.lit 2),   -- 64
      .jmp 115,   -- 65
      .br (.and (.eq (.var "m3") (.lit 1)) (.eq (.var "klen") (.lit 8))) 69,   -- 66
      .assign "kid" (.lit 3),   -- 67
      .jmp 115,   -- 68
      .br (.and (.eq (.var "m4") (.lit 1)) (.eq (.var "klen") (.lit 8))) 72,   -- 69
      .assign "kid" (.lit 4),   -- 70
      .jmp 115,   -- 71
      .br (.and (.eq (.var "m5") (.lit 1)) (.eq (.var "klen") (.lit 7))) 75,   -- 72
      .assign "kid" (.lit 5),   -- 73
      .jmp 115,   -- 74
      .br (.and (.eq (.var "m6") (.lit 1)) (.eq (.var "klen") (.lit 19))) 78,   -- 75
      .assign "kid" (.lit 6),   -- 76
      .jmp 115,   -- 77
      .br (.and (.eq (.var "m7") (.lit 1)) (.eq (.var "klen") (.lit 11))) 81,   -- 78
      .assign "kid" (.lit 7),   -- 79
      .jmp 115,   -- 80
      .br (.and (.eq (.var "m8") (.lit 1)) (.eq (.var "klen") (.lit 7))) 84,   -- 81
      .assign "kid" (.lit 8),   -- 82
      .jmp 115,   -- 83
      .br (.and (.eq (.var "m9") (.lit 1)) (.eq (.var "klen") (.lit 6))) 87,   -- 84
      .assign "kid" (.lit 9),   -- 85
      .jmp 115,   -- 86
      .br (.and (.eq (.var "m10") (.lit 1)) (.eq (.var "klen") (.lit 7))) 90,   -- 87
      .assign "kid" (.lit 10),   -- 88
      .jmp 115,   -- 89
      .br (.and (.eq (.var "m11") (.lit 1)) (.eq (.var "klen") (.lit 8))) 93,   -- 90
      .assign "kid" (.lit 11),   -- 91
      .jmp 115,   -- 92
      .br (.and (.eq (.var "m12") (.lit 1)) (.eq (.var "klen") (.lit 4))) 96,   -- 93
      .assign "kid" (.lit 12),   -- 94
      .jmp 115,   -- 95
      .br (.and (.eq (.var "m13") (.lit 1)) (.eq (.var "klen") (.lit 2))) 99,   -- 96
      .assign "kid" (.lit 13),   -- 97
      .jmp 115,   -- 98
      .br (.and (.eq (.var "m14") (.lit 1)) (.eq (.var "klen") (.lit 4))) 102,   -- 99
      .assign "kid" (.lit 14),   -- 100
      .jmp 115,   -- 101
      .br (.and (.eq (.var "m15") (.lit 1)) (.eq (.var "klen") (.lit 5))) 105,   -- 102
      .assign "kid" (.lit 15),   -- 103
      .jmp 115,   -- 104
      .br (.and (.eq (.var "m16") (.lit 1)) (.eq (.var "klen") (.lit 10))) 108,   -- 105
      .assign "kid" (.lit 16),   -- 106
      .jmp 115,   -- 107
      .br (.and (.eq (.var "m17") (.lit 1)) (.eq (.var "klen") (.lit 6))) 111,   -- 108
      .assign "kid" (.lit 17),   -- 109
      .jmp 115,   -- 110
      .br (.and (.eq (.var "m18") (.lit 1)) (.eq (.var "klen") (.lit 2))) 114,   -- 111
      .assign "kid" (.lit 18),   -- 112
      .jmp 115,   -- 113
      .assign "kid" (.lit 99),   -- 114
      .jmp 116,   -- 115
      .assign "ok" (.lit 0),   -- 116
      .br (.or (.eq (.var "vph") (.lit 2)) (.eq (.var "vph") (.lit 5))) 120,   -- 117
      .assign "ok" (.lit 1),   -- 118
      .jmp 120,   -- 119
      .br (.and (.eq (.var "vph") (.lit 3)) (.lt (.lit 0) (.var "nd"))) 123,   -- 120
      .assign "ok" (.lit 1),   -- 121
      .jmp 123,   -- 122
      .br (.eq (.var "vbad") (.lit 0)) 125,   -- 123
      .jmp 126,   -- 124
      .assign "ok" (.lit 0),   -- 125
      .br (.eq (.var "kid") (.lit 0)) 133,   -- 126
      .br (.and (.eq (.var "st") (.lit 1)) (.eq (.var "ok") (.lit 1))) 131,   -- 127
      .assign "fd" (.var "val"),   -- 128
      .assign "fd_set" (.lit 1),   -- 129
      .jmp 132,   -- 130
      .assign "err" (.lit 1),   -- 131
      .jmp 210,   -- 132
      .br (.eq (.var "kid") (.lit 1)) 144,   -- 133
      .br (.and (.eq (.var "st") (.lit 1)) (.eq (.var "ok") (.lit 1))) 142,   -- 134
      .assign "ft" (.sub (.mod (.var "val") (.lit 65536)) (.mod (.var "val") (.lit 4096))),   -- 135
      .br (.or (.or (.or (.or (.or (.or (.eq (.var "ft") (.lit 49152)) (.eq (.var "ft") (.lit 32768))) (.eq (.var "ft") (.lit 16384))) (.eq (.var "ft") (.lit 40960))) (.eq (.var "ft") (.lit 8192))) (.eq (.var "ft") (.lit 24576))) (.eq (.var "ft") (.lit 4096))) 140,   -- 136
      .assign "rmode" (.var "val"),   -- 137
      .assign "rmode_set" (.lit 1),   -- 138
      .jmp 141,   -- 139
      .assign "err" (.lit 1),   -- 140
      .jmp 143,   -- 141
      .assign "err" (.lit 1),   -- 142
      .jmp 210,   -- 143
      .br (.eq (.var "kid") (.lit 2)) 151,   -- 144
      .br (.and (.and (.eq (.var "st") (.lit 1)) (.eq (.var "ok") (.lit 1))) (.ne (.var "val") (.sym "UINT32_MAX" 4294967295))) 149,   -- 145
      .assign "uid" (.var "val"),   -- 146
      .assign "uid_set" (.lit 1),   -- 147
      .jmp 150,   -- 148
      .assign "err" (.lit 1),   -- 149
      .jmp 210,   -- 150
      .br (.eq (.var "kid") (.lit 3)) 158,   -- 151
      .br (.and (.and (.eq (.var "st") (.lit 1)) (.eq (.var "ok") (.lit 1))) (.ne (.var "val") (.sym "UINT32_MAX" 4294967295))) 156,   -- 152
      .assign "gid" (.var "val"),   -- 153
      .assign "gid_set" (.lit 1),   -- 154
      .jmp 157,   -- 155
      .assign "err" (.lit 1),   -- 156
      .jmp 210,   -- 157
      .br (.eq (.var "kid") (.lit 4)) 164,   -- 158
      .br (.and (.eq (.var "st") (.lit 1)) (.eq (.var "ok") (.lit 1))) 162,   -- 159
      .assign "mread" (.var "val"),   -- 160
      .jmp 163,   -- 161
      .assign "err" (.lit 1),   -- 162
      .jmp 210,   -- 163
      .br (.eq (.var "kid") (.lit 5)) 167,   -- 164
      .assign "err" (.lit 1),   -- 165
      .jmp 210,   -- 166
      .br (.eq (.var "kid") (.lit 6)) 173,   -- 167
      .br (.eq (.var "st") (.lit 0)) 171,   -- 168
      .assign "dperm" (.lit 1),   -- 169
      .jmp 172,   -- 170
      .assign "err" (.lit 1),   -- 171
      .jmp 210,   -- 172
      .br (.eq (.var "kid") (.lit 7)) 179,   -- 173
      .br (.eq (.var "st") (.lit 0)) 177,   -- 174
      .assign "aother" (.lit 1),   -- 175
      .jmp 178,   -- 176
      .assign "err" (.lit 1),   -- 177
      .jmp 210,   -- 178
      .br (.eq (.var "kid") (.lit 8)) 185,   -- 179
      .br (.and (.eq (.var "st") (.lit 1)) (.and (.lt (.lit 0) (.var "vlen")) (.eq (.var "nsub") (.lit 0)))) 183,   -- 180
      .assign "nsub" (.lit 1),   -- 181
      .jmp 184,   -- 182
      .assign "err" (.lit 1),   -- 183
      .jmp 210,   -- 184
      .br (.eq (.var "kid") (.lit 9)) 191,   -- 185
      .br (.and (.eq (.var "st") (.lit 1)) (.and (.lt (.lit 0) (.var "vlen")) (.eq (.var "nsrc") (.lit 0)))) 189,   -- 186
      .assign "nsrc" (.lit 1),   -- 187
      .jmp 190,   -- 188
      .assign "err" (.lit 1),   -- 189
      .jmp 210,   -- 190
      .br (.eq (.var "kid") (.lit 10)) 193,   -- 191
      .jmp 210,   -- 192
      .br (.eq (.var "kid") (.lit 11)) 195,   -- 193
      .jmp 210,   -- 194
      .br (.eq (.var "kid") (.lit 12)) 197,   -- 195
      .jmp 210,   -- 196
      .br (.eq (.var "kid") (.lit 13)) 199,   -- 197
      .jmp 210,   -- 198
      .br (.eq (.var "kid") (.lit 14)) 201,   -- 199
      .jmp 210,   -- 200
      .br (.eq (.var "kid") (.lit 15)) 203,   -- 201
      .jmp 210,   -- 202
      .br (.eq (.var "kid") (.lit 16)) 205,   -- 203
      .jmp 210,   -- 204
      .br (.eq (.var "kid") (.lit 17)) 207,   -- 205
      .jmp 210,   -- 206
      .br (.eq (.var "kid") (.lit 18)) 209,   -- 207
      .jmp 210,   -- 208
      .assign "err" (.lit 1),   -- 209
      .assign "st" (.lit 0),   -- 210
      .assign "klen" (.lit 0),   -- 211
      .assign "m0" (.lit 1),   -- 212
      .assign "m1" (.lit 1),   -- 213
      .assign "m2" (.lit 1),   -- 214
      .assign "m3" (.lit 1),   -- 215
      .assign "m4" (.lit 1),   -- 216
      .assign "m5" (.lit 1),   -- 217
      .assign "m6" (.lit 1),   -- 218
      .assign "m7" (.lit 1),   -- 219
      .assign "m8" (.lit 1),   -- 220
      .assign "m9" (.lit 1),   -- 221
      .assign "m10" (.lit 1),   -- 222
      .assign "m11" (.lit 1),   -- 223
      .assign "m12" (.lit 1),   -- 224
      .assign "m13" (.lit 1),   -- 225
      .assign "m14" (.lit 1),   -- 226
      .assign "m15" (.lit 1),   -- 227
      .assign "m16" (.lit 1),   -- 228
      .assign "m17" (.lit 1),   -- 229
      .assign "m18" (.lit 1),   -- 230
      .assign "kid" (.lit 99),   -- 231
      .assign "vph" (.lit 0),   -- 232
      .assign "base" (.lit 0),   -- 233
      .assign "val" (.lit 0),   -- 234
      .assign "nd" (.lit 0),   -- 235
      .assign "vbad" (.lit 0),   -- 236
      .assign "vlen" (.lit 0),   -- 237
      .jmp 427,   -- 238
      .br (.eq (.var "st") (.lit 0)) 360,   -- 239
      .br (.eq (.var "b") (.sym "'='" 61)) 301,   -- 240
      .br (.and (.eq (.var "m0") (.lit 1)) (.eq (.var "klen") (.lit 2))) 244,   -- 241
      .assign "kid" (.lit 0),   -- 242
      .jmp 299,   -- 243
      .br (.and (.eq (.var "m1") (.lit 1)) (.eq (.var "klen") (.lit 8))) 247,   -- 244
      .assign "kid" (.lit 1),   -- 245
      .jmp 299,   -- 246
      .br (.and (.eq (.var "m2") (.lit 1)) (.eq (.var "klen") (.lit 7))) 250,   -- 247
      .assign "kid" (.lit 2),   -- 248
      .jmp 299,   -- 249
      .br (.and (.eq (.var "m3") (.lit 1)) (.eq (.var "klen") (.lit 8))) 253,   -- 250
      .assign "kid" (.lit 3),   -- 251
      .jmp 299,   -- 252
      .br (.and (.eq (.var "m4") (.lit 1)) (.eq (.var "klen") (.lit 8))) 256,   -- 253
      .assign "kid" (.lit 4),   -- 254
      .jmp 299,   -- 255
      .br (.and (.eq (.var "m5") (.lit 1)) (.eq (.var "klen") (.lit 7))) 259,   -- 256
      .assign "kid" (.lit 5),   -- 257
      .jmp 299,   -- 258
      .br (.and (.eq (.var "m6") (.lit 1)) (.eq (.var "klen") (.lit 19))) 262,   -- 259
      .assign "kid" (.lit 6),   -- 260
      .jmp 299,   -- 261
      .br (.and (.eq (.var "m7") (.lit 1)) (.eq (.var "klen") (.lit 11))) 265,   -- 262
      .assign "kid" (.lit 7),   -- 263
      .jmp 299,   -- 264
      .br (.and (.eq (.var "m8") (.lit 1)) (.eq (.var "klen") (.lit 7))) 268,   -- 265
      .assign "kid" (.lit 8),   -- 266
      .jmp 299,   -- 267
      .br (.and (.eq (.var "m9") (.lit 1)) (.eq (.var "klen") (.lit 6))) 271,   -- 268
      .assign "kid" (.lit 9),   -- 269
      .jmp 299,   -- 270
      .br (.and (.eq (.var "m10") (.lit 1)) (.eq (.var "klen") (.lit 7))) 274,   -- 271
      .assign "kid" (.lit 10),   -- 272
      .jmp 299,   -- 273
      .br (.and (.eq (.var "m11") (.lit 1)) (.eq (.var "klen") (.lit 8))) 277,   -- 274
      .assign "kid" (.lit 11),   -- 275
      .jmp 299,   -- 276
      .br (.and (.eq (.var "m12") (.lit 1)) (.eq (.var "klen") (.lit 4))) 280,   -- 277
      .assign "kid" (.lit 12),   -- 278
      .jmp 299,   -- 279
      .br (.and (.eq (.var "m13") (.lit 1)) (.eq (.var "klen") (.lit 2))) 283,   -- 280
      .assign "kid" (.lit 13),   -- 281
      .jmp 299,   -- 282
      .br (.and (.eq (.var "m14") (.lit 1)) (.eq (.var "klen") (.lit 4))) 286,   -- 283
      .assign "kid" (.lit 14),   -- 284
      .jmp 299,   -- 285
      .br (.and (.eq (.var "m15") (.lit 1)) (.eq (.var "klen") (.lit 5))) 289,   -- 286
      .assign "kid" (.lit 15),   -- 287
      .jmp 299,   -- 288
      .br (.and (.eq (.var "m16") (.lit 1)) (.eq (.var "klen") (.lit 10))) 292,   -- 289
      .assign "kid" (.lit 16),   -- 290
      .jmp 299,   -- 291
      .br (.and (.eq (.var "m17") (.lit 1)) (.eq (.var "klen") (.lit 6))) 295,   -- 292
      .assign "kid" (.lit 17),   -- 293
      .jmp 299,   -- 294
      .br (.and (.eq (.var "m18") (.lit 1)) (.eq (.var "klen") (.lit 2))) 298,   -- 295
      .assign "kid" (.lit 18),   -- 296
      .jmp 299,   -- 297
      .assign "kid" (.lit 99),   -- 298
      .assign "st" (.lit 1),   -- 299
      .jmp 359,   -- 300
      .br (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 102)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 356))) 303,   -- 301
      .jmp 304,   -- 302
      .assign "m0" (.lit 0),   -- 303
      .br (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 114)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 623))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 884))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1133))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1391))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1636))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1893))) 306,   -- 304
      .jmp 307,   -- 305
      .assign "m1" (.lit 0),   -- 306
      .br (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 117)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 371))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 613))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 882))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1119))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1385))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1636))) 309,   -- 307
      .jmp 310,   -- 308
      .assign "m2" (.lit 0),   -- 309
      .br (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 103)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 370))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 623))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 885))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1136))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1375))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1641))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1892))) 312,   -- 310
      .jmp 313,   -- 311
      .assign "m3" (.lit 0),   -- 312
      .br (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 109)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 353))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 632))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 863))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1138))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1381))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1633))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1892))) 315,   -- 313
      .jmp 316,   -- 314
      .assign "m4" (.lit 0),   -- 315
      .br (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 98)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 364))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 619))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 883))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1129))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1402))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1637))) 318,   -- 316
      .jmp 319,   -- 317
      .assign "m5" (.lit 0),   -- 318
      .br (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 100)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 357))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 614))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 865))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1141))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1388))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1652))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1887))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2160))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2405))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2674))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2925))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 3177))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 3443))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 3699))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 3945))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 4207))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 4462))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 4723))) 321,   -- 319
      .jmp 322,   -- 320
      .assign "m6" (.lit 0),   -- 321
      .br (.or (.or (.or (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 97)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 364))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 620))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 879))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1143))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1375))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1647))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1908))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2152))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2405))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2674))) 324,   -- 322
      .jmp 325,   -- 323
      .assign "m7" (.lit 0),   -- 324
      .br (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 115)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 373))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 610))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 884))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1145))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1392))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1637))) 327,   -- 325
      .jmp 328,   -- 326
      .assign "m8" (.lit 0),   -- 327
      .br (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 115)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 629))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 882))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1123))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1381))) 330,   -- 328
      .jmp 331,   -- 329
      .assign "m9" (.lit 0),   -- 330
      .br (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 100)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 361))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 626))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 883))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1145))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1390))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1635))) 333,   -- 331
      .jmp 334,   -- 332
      .assign "m10" (.lit 0),   -- 333
      .br (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 108)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 353))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 634))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 889))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1140))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1385))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1645))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1893))) 336,   -- 334
      .jmp 337,   -- 335
      .assign "m11" (.lit 0),   -- 336
      .br (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 109)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 353))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 622))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 868))) 339,   -- 337
      .jmp 340,   -- 338
      .assign "m12" (.lit 0),   -- 339
      .br (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 114)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) 342,   -- 340
      .jmp 343,   -- 341
      .assign "m13" (.lit 0),   -- 342
      .br (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 115)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 377))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 622))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 867))) 345,   -- 343
      .jmp 346,   -- 344
      .assign "m14" (.lit 0),   -- 345
      .br (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 97)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 371))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 633))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 878))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1123))) 348,   -- 346
      .jmp 349,   -- 347
      .assign "m15" (.lit 0),   -- 348
      .br (.or (.or (.or (.or (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 620))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 865))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1146))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1401))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1652))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1897))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2157))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 2405))) 351,   -- 349
      .jmp 352,   -- 350
      .assign "m16" (.lit 0),   -- 351
      .br (.or (.or (.or (.or (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 110)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 367))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 621))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 865))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1134))) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 1380))) 354,   -- 352
      .jmp 355,   -- 353
      .assign "m17" (.lit 0),   -- 354
      .br (.or (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 114)) (.eq (.add (.mul (.var "klen") (.lit 256)) (.var "b")) (.lit 375))) 357,   -- 355
      .jmp 358,   -- 356
      .assign "m18" (.lit 0),   -- 357
      .assign "klen" (.add (.var "klen") (.lit 1)),   -- 358
      .jmp 427,   -- 359
      .assign "vlen" (.add (.var "vlen") (.lit 1)),   -- 360
      .br (.eq (.var "vbad") (.lit 0)) 427,   -- 361
      .assign "d" (.lit 99),   -- 362
      .br (.and (.lt (.lit 47) (.var "b")) (.lt (.var "b") (.lit 58))) 366,   -- 363
      .assign "d" (.sub (.var "b") (.lit 48)),   -- 364
      .jmp 366,   -- 365
      .br (.and (.lt (.lit 96) (.var "b")) (.lt (.var "b") (.lit 103))) 369,   -- 366
      .assign "d" (.sub (.var "b") (.lit 87)),   -- 367
      .jmp 369,   -- 368
      .br (.and (.lt (.lit 64) (.var "b")) (.lt (.var "b") (.lit 71))) 372,   -- 369
      .assign "d" (.sub (.var "b") (.lit 55)),   -- 370
      .jmp 372,   -- 371
      .assign "go" (.lit 1),   -- 372
      .br (.eq (.var "vph") (.lit 0)) 379,   -- 373
      .assign "vph" (.lit 1),   -- 374
      .br (.eq (.var "b") (.sym "'+'" 43)) 378,   -- 375
      .assign "go" (.lit 0),   -- 376
      .jmp 378,   -- 377
      .jmp 379,   -- 378
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 1))) 392,   -- 379
      .br (.eq (.var "kid") (.lit 1)) 384,   -- 380
      .assign "base" (.lit 8),   -- 381
      .assign "vph" (.lit 3),   -- 382
      .jmp 391,   -- 383
      .br (.eq (.var "b") (.sym "'0'" 48)) 389,   -- 384
      .assign "vph" (.lit 2),   -- 385
      .assign "nd" (.lit 1),   -- 386
      .assign "go" (.lit 0),   -- 387
      .jmp 391,   -- 388
      .assign "base" (.lit 10),   -- 389
      .assign "vph" (.lit 3),   -- 390
      .jmp 413,   -- 391
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 2))) 400,   -- 392
      .br (.or (.eq (.var "b") (.sym "'x'" 120)) (.eq (.var "b") (.sym "'X'" 88))) 397,   -- 393
      .assign "vph" (.lit 4),   -- 394
      .assign "go" (.lit 0),   -- 395
      .jmp 399,   -- 396
      .assign "base" (.lit 8),   -- 397
      .assign "vph" (.lit 3),   -- 398
      .jmp 413,   -- 399
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 4))) 409,   -- 400
      .br (.lt (.var "d") (.lit 16)) 406,   -- 401
      .assign "base" (.lit 16),   -- 402
      .assign "nd" (.lit 0),   -- 403
      .assign "vph" (.lit 3),   -- 404
      .jmp 408,   -- 405
      .assign "vbad" (.lit 1),   -- 406
      .assign "go" (.lit 0),   -- 407
      .jmp 413,   -- 408
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 5))) 413,   -- 409
      .assign "vbad" (.lit 1),   -- 410
      .assign "go" (.lit 0),   -- 411
      .jmp 413,   -- 412
      .br (.and (.eq (.var "go") (.lit 1)) (.eq (.var "vph") (.lit 3))) 426,   -- 413
      .br (.lt (.var "d") (.var "base")) 421,   -- 414
      .assign "val" (.add (.mul (.var "val") (.var "base")) (.var "d")),   -- 415
      .assign "nd" (.add (.var "nd") (.lit 1)),   -- 416
      .br (.lt (.sym "UINT32_MAX" 4294967295) (.var "val")) 420,   -- 417
      .assign "vbad" (.lit 1),   -- 418
      .jmp 420,   -- 419
      .jmp 425,   -- 420
      .br (.and (.eq (.var "b") (.sym "'\\n'" 10)) (.lt (.lit 0) (.var "nd"))) 424,   -- 421
      .assign "vph" (.lit 5),   -- 422
      .jmp 425,   -- 423
      .assign "vbad" (.lit 1),   -- 424
      .jmp 426,   -- 425
      .jmp 427,   -- 426
      .assign "i" (.add (.var "i") (.lit 1)),   -- 427
      .jmp 48,   -- 428
      .store (Ref.at "o_fd" (.var "o")) (.var "fd"),   -- 429
      .store (Ref.at "o_fd_set" (.var "o")) (.var "fd_set"),   -- 430
      .store (Ref.at "o_rmode" (.var "o")) (.var "rmode"),   -- 431
      .store (Ref.at "o_rmode_set" (.var "o")) (.var "rmode_set"),   -- 432
      .store (Ref.at "o_uid" (.var "o")) (.var "uid"),   -- 433
      .store (Ref.at "o_uid_set" (.var "o")) (.var "uid_set"),   -- 434
      .store (Ref.at "o_gid" (.var "o")) (.var "gid"),   -- 435
      .store (Ref.at "o_gid_set" (.var "o")) (.var "gid_set"),   -- 436
      .store (Ref.at "o_mread" (.var "o")) (.var "mread"),   -- 437
      .store (Ref.at "o_dperm" (.var "o")) (.var "dperm"),   -- 438
      .store (Ref.at "o_aother" (.var "o")) (.var "aother"),   -- 439
      .store (Ref.at "o_nsub" (.var "o")) (.var "nsub"),   -- 440
      .store (Ref.at "o_nsrc" (.var "o")) (.var "nsrc")   -- 441
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

/-! ## The listing's shape -/

def loopH : Nat := 48
def loopJ : Nat := 427
def progN : Nat := 442
/-- The loop's instructions a byte, and the rest (the prelude's 48
and the stores' 14). -/
def optsW : Nat := 381
def optsC : Nat := 62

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
   | some x => (x != "i" && x != "s" && x != "len") || p == 47 || p == loopJ
   | none => true) &&
  (!loadsByte ins || p == 50) &&
  (match target ins with
   | some t => fwd p t || p == loopH || p == loopJ + 1
   | none => true)

set_option maxRecDepth 200000 in
theorem table : ∀ p, p < progN → ok p (progL[p]?.getD .fence) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem progL_len : progL.length = progN := by decide

set_option maxRecDepth 100000 in
theorem at47 : progL[47]? = some (.assign "i" (.lit 0)) := by decide
set_option maxRecDepth 100000 in
theorem at48 : progL[48]? =
    some (.br (.and (.lt (.var "i") (.add (.var "len") (.lit 1))) (.eq (.var "err") (.lit 0))) 429) := by decide
set_option maxRecDepth 100000 in
theorem at49 : progL[49]? = some (.br (.lt (.var "i") (.var "len")) 52) := by decide
set_option maxRecDepth 100000 in
theorem at50 : progL[50]? = some (.load "b" (Ref.at "pbyte" (.add (.var "s") (.var "i")))) := by decide
set_option maxRecDepth 100000 in
theorem at427 : progL[427]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by decide
set_option maxRecDepth 100000 in
theorem at428 : progL[428]? = some (.jmp 48) := by decide

/-! ## The invariant and the measure -/

/-- With `s0` and `len0` the string's address and length. -/
def Inv (s0 n0 : Nat) (c : Cpu) : Prop :=
  c.l "s" = s0 ∧ c.l "len" = n0 ∧ c.pc ≤ progN ∧
  (loopH ≤ c.pc → c.pc ≤ loopJ + 1 → c.l "i" ≤ n0 + 1) ∧
  (loopH < c.pc → c.pc ≤ loopJ → c.l "i" ≤ n0) ∧
  (c.pc = 50 → c.l "i" < n0)

/-- The instructions left, at most. -/
def mu (n0 : Nat) (c : Cpu) : Nat :=
  if c.pc < loopH then (n0 + 2) * optsW + 14 + (loopH - c.pc)
  else if c.pc ≤ loopJ then (n0 + 1 - c.l "i") * optsW + (loopJ + 2 - c.pc) + 14
  else if c.pc = loopJ + 1 then (n0 + 1 - c.l "i") * optsW + optsW + 1 + 14
  else progN - c.pc

def Inside (s0 n0 : Nat) (t : List Nat) : Prop := ∀ b, b ∈ t → s0 ≤ b ∧ b < s0 + n0

/-- A move forward that stays in its part, writing none of `s`,
`len`, `i` and landing on no read: `Inv` stays and `mu` goes down. -/
theorem fwd_good {s0 n0 : Nat} {c c' : Cpu} (hI : Inv s0 n0 c)
    (hs : c'.l "s" = c.l "s") (hn : c'.l "len" = c.l "len") (hi : c'.l "i" = c.l "i")
    (hlt : c.pc < c'.pc) (hle : c'.pc ≤ progN) (hpre : c.pc < loopH → c'.pc < loopH)
    (hbody : loopH ≤ c.pc → c.pc ≤ loopJ → c'.pc ≤ loopJ) (hx : c.pc ≠ loopH) (h50 : c'.pc ≠ 50) :
    Inv s0 n0 c' ∧ mu n0 c' < mu n0 c := by
  obtain ⟨a, b, _, d, e, _⟩ := hI
  simp only [Inv, mu, loopH, loopJ, progN, optsW] at *
  refine ⟨⟨by rw [hs, a], by rw [hn, b], hle, fun h h' => ?_, fun h h' => ?_, fun h => absurd h h50⟩, ?_⟩
  · rw [hi]; by_cases hc : c.pc < 48
    · have := hpre hc; omega
    · exact d (by omega) (by have := hbody (by omega); omega)
  · rw [hi]; by_cases hc : c.pc < 48
    · have := hpre hc; omega
    · exact e (by omega) (by have := hbody (by omega); omega)
  · rw [hi]
    by_cases hc : c.pc < 48
    · have h' := hpre hc
      simp only [hc, h', ↓reduceIte]; omega
    · by_cases hc2 : c.pc ≤ 427
      · have h3 := hbody (by omega) hc2
        have h4 := e (by omega) hc2
        have h5 : ¬ c'.pc < 48 := by omega
        simp only [hc, hc2, h3, h5, ↓reduceIte]; omega
      · have h5 : ¬ c'.pc < 48 := by omega
        have h6 : ¬ c'.pc ≤ 427 := by omega
        have h7 : ¬ c'.pc = 428 := by omega
        by_cases h8 : c.pc = 428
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
  by_cases e47 : c.pc = 47
  · have := ins_eq hins (e47 ▸ at47); subst this
    simp only [execInstr, rd, List.append_nil]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  by_cases e48 : c.pc = 48
  · have := ins_eq hins (e48 ▸ at48); subst this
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
  by_cases e49 : c.pc = 49
  · have := ins_eq hins (e49 ▸ at49); subst this
    have hi := h2 (by omega) (by omega)
    simp only [execInstr, rd, List.append_nil]
    by_cases hc : c.l "i" < c.l "len"
    · have hc' : Cond.eval c (.lt (.var "i") (.var "len")) = true := by simp [Cond.eval, Expr.eval, hc]
      simp only [hc', ite_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
    · have hc' : Cond.eval c (.lt (.var "i") (.var "len")) = false := by simp [Cond.eval, Expr.eval, hc]
      simp only [hc']
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  by_cases e50 : c.pc = 50
  · have := ins_eq hins (e50 ▸ at50); subst this
    have hi := h3 e50
    have hi2 := h2 (by omega) (by omega)
    simp only [execInstr]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    any_goals fin
    intro b hb
    simp only [rd, Ref.at_name, ite_true, Ref.eval_at, Expr.eval, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hb
    · exact ht b hb
    · rw [hb, hs]; omega
  by_cases e427 : c.pc = 427
  · have := ins_eq hins (e427 ▸ at427); subst this
    have hi := h2 (by omega) (by omega)
    simp only [execInstr, rd, List.append_nil]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  by_cases e428 : c.pc = 428
  · have := ins_eq hins (e428 ▸ at428); subst this
    have hi := h1 (by omega) (by omega)
    simp only [execInstr, rd, List.append_nil]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ht⟩ <;> fin
  -- Every other instruction: forward, in its part, writing no `i`, `s` or `len`, reading no byte.
  have hfwd : ∀ tg, fwd c.pc tg = true → c.pc < tg ∧ (c.pc < loopH → tg < loopH) ∧
      (loopH ≤ c.pc → c.pc ≤ loopJ → tg ≤ loopJ) ∧ tg ≤ progN := by
    intro tg h
    simp only [fwd, Bool.and_eq_true, decide_eq_true_eq, loopH, loopJ, progN] at h ⊢
    obtain ⟨a, b⟩ := h
    by_cases p1 : c.pc < 48
    · simp only [p1, ↓reduceIte] at b
      have := of_decide_eq_true b
      exact ⟨a, fun _ => this, fun h _ => absurd h (by omega), by omega⟩
    · by_cases p2 : c.pc ≤ 427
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
    simp [ok, basic, writes, loadsByte, target, e47, e427, loopJ] at hok
    simp only [execInstr, rd, List.append_nil]
    exact go _ (by simp [upd_apply, Ne.symm hok.1.2]) (by simp [upd_apply, Ne.symm hok.2])
      (by simp [upd_apply, Ne.symm hok.1.1]) seq
  | load x r =>
    simp [ok, basic, writes, loadsByte, target, e47, e427, e50, loopJ] at hok
    have hr : rd c (.load x r) = [] := by simp [rd, hok.2]
    simp only [execInstr, hr, List.append_nil]
    exact go _ (by simp [upd_apply, Ne.symm hok.1.1.2]) (by simp [upd_apply, Ne.symm hok.1.2])
      (by simp [upd_apply, Ne.symm hok.1.1.1]) seq
  | store r e =>
    simp only [execInstr, rd, List.append_nil]
    exact go _ rfl rfl rfl seq
  | br cond tg =>
    simp [ok, basic, writes, loadsByte, target, e48, e428, loopH, loopJ] at hok
    have hf := hfwd tg hok
    simp only [execInstr, rd, List.append_nil]
    cases Cond.eval c cond
    · exact go { c with pc := tg } rfl rfl rfl hf
    · exact go { c with pc := c.pc + 1 } rfl rfl rfl seq
  | jmp tg =>
    simp [ok, basic, writes, loadsByte, target, e48, e428, loopH, loopJ] at hok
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
  by_cases a : c.pc < 48
  · simp only [a, ↓reduceIte]; omega
  · by_cases b : c.pc ≤ 427
    · simp only [a, b, ↓reduceIte]; omega
    · by_cases d : c.pc = 427 + 1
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

end Files.FuseOpts
