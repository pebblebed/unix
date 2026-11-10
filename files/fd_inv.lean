-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fd_w1
import files.fd_w2
import files.fd_w3

/-!
# files/fd_inv.lean

The step theorem over files/fd.lean's invariant, assembled from its
windows (files/fd_w1.lean to fd_w3.lean), lifted to every reachable
state of the abstract program, carried to the concrete program (the
adaptive lock's real bodies inlined, as the C has them) by
model/Refine.lean, and the theorems read off it.
-/

set_option warningAsError true

namespace Files.Fd
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  by_cases h0 : (s.cpu k).pc < 30
  · exact inv_step_w0 s k v h h0
  by_cases h1 : (s.cpu k).pc < 60
  · exact inv_step_w1 s k v h (by omega) h1
  by_cases h2 : (s.cpu k).pc < 90
  · exact inv_step_w2 s k v h (by omega) h2
  by_cases h3 : (s.cpu k).pc < 120
  · exact inv_step_w3 s k v h (by omega) h3
  by_cases h4 : (s.cpu k).pc < 150
  · exact inv_step_w4 s k v h (by omega) h4
  by_cases h5 : (s.cpu k).pc < 180
  · exact inv_step_w5 s k v h (by omega) h5
  by_cases h6 : (s.cpu k).pc < 210
  · exact inv_step_w6 s k v h (by omega) h6
  by_cases h7 : (s.cpu k).pc < 240
  · exact inv_step_w7 s k v h (by omega) h7
  by_cases h8 : (s.cpu k).pc < 270
  · exact inv_step_w8 s k v h (by omega) h8
  by_cases h9 : (s.cpu k).pc < 300
  · exact inv_step_w9 s k v h (by omega) h9
  by_cases h10 : (s.cpu k).pc < 330
  · exact inv_step_w10 s k v h (by omega) h10
  · exact inv_step_w11 s k v h (by omega)

theorem inv_reach {s : Sys n} (h : Reach progA (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## The concrete program

The pc map is computed from the program's one statement: the two
programs are `test` over the real and the abstract bodies, walked
together; an acquire's or a release's real body maps by the
specification's tables (concurrency/adaptive_spec.lean), everything
else one to one. -/

def phiOf : Stmt → Stmt → Nat → List Nat
  | .seq a b, .seq a' b', p => phiOf a a' p ++ phiOf b b' (p + a'.size)
  | .ite _ t e, .ite _ t' e', p =>
      [p] ++ phiOf t t' (p + 1) ++ [p + 1 + t'.size] ++ phiOf e e' (p + 1 + t'.size + 1)
  | .«while» _ b, .«while» _ b', p => [p] ++ phiOf b b' (p + 1) ++ [p + 1 + b'.size]
  | .call txt b, .call _ b', p =>
      if txt.startsWith "adaptive_acquire" then acquireMap.map (· + p)
      else if txt.startsWith "adaptive_release" then releaseMap.map (· + p)
      else phiOf b b' p
  | .ghost b, .ghost b', p => phiOf b b' p
  | .block b, .block b', p => phiOf b b' p
  | s, _, p => (List.range s.size).map (· + p)

/-- The pc map, printed by `phiOf` (the `#guard` below keeps the two
together); a literal, so `decide` reads it. -/
def phiTable : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
   27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 39, 39, 39, 39, 39, 34, 35, 35, 35, 35, 35, 35,
   35, 35, 36, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 40, 41, 42, 43, 44,
   45, 46, 47, 48, 49, 50, 51, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52,
   52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
   62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85,
   86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 101, 101, 101, 101, 101, 96, 97, 97,
   97, 97, 97, 97, 97, 97, 98, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101,
   101, 101, 102, 103, 104, 105, 106, 107, 108, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109,
   109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109,
   109, 109, 109, 110, 111, 112, 113, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115,
   115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115,
   115, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132,
   133, 134, 135, 137, 137, 137, 137, 137, 137, 132, 133, 133, 133, 133, 133, 133, 133, 133, 134,
   135, 135, 135, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 138, 139, 140,
   141, 142, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143,
   143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 144, 145, 146, 147,
   148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 161, 161, 161, 161, 161, 161, 156,
   157, 157, 157, 157, 157, 157, 157, 157, 158, 159, 159, 159, 161, 161, 161, 161, 161, 161, 161,
   161, 161, 161, 161, 161, 161, 162, 163, 164, 165, 166, 166, 166, 166, 166, 166, 166, 166, 166,
   166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166,
   166, 166, 166, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181,
   182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 194, 194, 194, 194, 194, 194, 189, 190,
   190, 190, 190, 190, 190, 190, 190, 191, 192, 192, 192, 194, 194, 194, 194, 194, 194, 194, 194,
   194, 194, 194, 194, 194, 195, 196, 197, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198,
   198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198,
   198, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 208, 208, 208, 208, 208, 208, 208,
   208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208, 208,
   208, 208, 208, 208, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222,
   223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 234, 234, 234, 234, 234, 229, 230, 230,
   230, 230, 230, 230, 230, 230, 231, 232, 232, 232, 234, 234, 234, 234, 234, 234, 234, 234, 234,
   234, 234, 234, 234, 235, 236, 237, 238, 239, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240,
   240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240,
   240, 240, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256,
   258, 258, 258, 258, 258, 258, 253, 254, 254, 254, 254, 254, 254, 254, 254, 255, 256, 256, 256,
   258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 258, 259, 260, 261, 262, 263, 264,
   265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265,
   265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 266, 267, 268, 269, 270, 271,
   272, 273, 274, 275, 276, 277, 278, 280, 280, 280, 280, 280, 280, 275, 276, 276, 276, 276, 276,
   276, 276, 276, 277, 278, 278, 278, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280,
   280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 293, 293, 293, 293, 293,
   293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293,
   293, 293, 293, 293, 293, 293, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305,
   306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324,
   325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342]

#guard phiOf (test acquire release) (test absAcquire absRelease) 0 == phiTable

/-- The words and locals the abstract program has: the client's, and
the lock's interface (`owner`, `current`, `me`, `self`, `old`). -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "slot" || w == "cloex" || w == "refs" ||
                      w == "fcnt" || w == "tlive" || w == "box"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" || x == "tab" ||
                      x == "nt" || x == "ok" || x == "src" || x == "i" || x == "f" || x == "e" ||
                      x == "bx" || x == "pt" || x == "fdt" || x == "nf" || x == "cloexec" ||
                      x == "minfd" || x == "r" || x == "s" || x == "fd" || x == "oldfd" ||
                      x == "newfd" || x == "of" || x == "on" || x == "pf" || x == "ov" || x == "sn"
    φ := fun p => phiTable.getD p 343 }

/-- The concrete program as a literal, so the check below reads it
rather than compiling it at every instruction. -/
def progCL : List Instr :=
[
    .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
    .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
    .br .tt 893,   -- 2
    .choose "op" (.lit 12),   -- 3
    .br (.eq (.var "op") (.lit 0)) 17,   -- 4
    .br (.eq (.var "tab") (.lit 0)) 16,   -- 5
    .choose "nt" (.lit 4),   -- 6
    .br (.ne (.var "nt") (.lit 0)) 14,   -- 7
    .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 8
    .br (.eq (.var "ok") (.lit 0)) 12,   -- 9
    .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 10
    .jmp 13,   -- 11
    .assign "nt" (.lit 0),   -- 12
    .jmp 14,   -- 13
    .assign "tab" (.var "nt"),   -- 14
    .jmp 16,   -- 15
    .jmp 853,   -- 16
    .br (.eq (.var "op") (.lit 1)) 121,   -- 17
    .br (.ne (.var "tab") (.lit 0)) 120,   -- 18
    .assign "src" (.var "tab"),   -- 19
    .choose "nt" (.lit 4),   -- 20
    .br (.ne (.var "nt") (.lit 0)) 28,   -- 21
    .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 22
    .br (.eq (.var "ok") (.lit 0)) 26,   -- 23
    .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 24
    .jmp 27,   -- 25
    .assign "nt" (.lit 0),   -- 26
    .jmp 28,   -- 27
    .br (.eq (.var "nt") (.sym "NULL" 0)) 31,   -- 28
    .jmp 113,   -- 29
    .jmp 31,   -- 30
    .assign "l" (.var "src"),   -- 31
    .assign "me" .cpu,   -- 32
    .load "self" (Ref.at "current" (.var "me")),   -- 33
    .br .tt 70,   -- 34
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 35
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 39,   -- 36
    .jmp 70,   -- 37
    .jmp 39,   -- 38
    .load "st" (Ref.at "state" (.var "old")),   -- 39
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 43,   -- 40
    .prim "pause",   -- 41
    .jmp 69,   -- 42
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 43
    .prim "preempt_disable",   -- 44
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 45
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 46
    .br (.ne (.var "sv") (.var "tk")) 51,   -- 47
    .prim "pause",   -- 48
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 49
    .jmp 47,   -- 50
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 51
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 52
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 58,   -- 53
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 54
    .prim "preempt_enable",   -- 55
    .jmp 70,   -- 56
    .jmp 69,   -- 57
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 58
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 59
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 60
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 61
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 62
    .load "st2" (Ref.at "state" (.var "self")),   -- 63
    .br (.eq (.var "st2") (.lit 0)) 68,   -- 64
    .prim "pause",   -- 65
    .load "st2" (Ref.at "state" (.var "self")),   -- 66
    .jmp 64,   -- 67
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 68
    .jmp 34,   -- 69
    .assign "i" (.lit 0),   -- 70
    .br (.lt (.var "i") (.sym "FD_MAX" 128)) 81,   -- 71
    .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.sym "FD_MAX" 128)) (.var "i"))),   -- 72
    .br (.ne (.var "f") (.sym "NULL" 0)) 77,   -- 73
    .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 74
    .store (Ref.at "slot" (.add (.mul (.var "nt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 75
    .jmp 77,   -- 76
    .load "e" (Ref.at "cloex" (.add (.mul (.var "src") (.sym "FD_MAX" 128)) (.var "i"))),   -- 77
    .store (Ref.at "cloex" (.add (.mul (.var "nt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "e"),   -- 78
    .assign "i" (.add (.var "i") (.lit 1)),   -- 79
    .jmp 71,   -- 80
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 81
    .load "w" (Ref.at "waiters" (.var "l")),   -- 82
    .br (.eq (.var "w") (.lit 0)) 86,   -- 83
    .jmp 113,   -- 84
    .jmp 86,   -- 85
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 86
    .prim "preempt_disable",   -- 87
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 88
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 89
    .br (.ne (.var "sv") (.var "tk")) 94,   -- 90
    .prim "pause",   -- 91
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 92
    .jmp 90,   -- 93
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 94
    .br (.eq (.var "cnt") (.lit 0)) 98,   -- 95
    .assign "more" (.lit 0),   -- 96
    .jmp 108,   -- 97
    .choose "t" (.lit 5),   -- 98
    .load "m" (Ref.at "onts" (.var "t")),   -- 99
    .br (.ne (.var "m") (.var "l")) 104,   -- 100
    .choose "t" (.lit 5),   -- 101
    .load "m" (Ref.at "onts" (.var "t")),   -- 102
    .jmp 100,   -- 103
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 104
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 105
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 106
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 107
    .br (.eq (.var "more") (.lit 0)) 111,   -- 108
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 109
    .jmp 111,   -- 110
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 111
    .prim "preempt_enable",   -- 112
    .br (.ne (.var "nt") (.lit 0)) 119,   -- 113
    .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 114
    .br (.ne (.var "bx") (.lit 0)) 118,   -- 115
    .assign "pt" (.var "nt"),   -- 116
    .jmp 118,   -- 117
    .jmp 119,   -- 118
    .jmp 120,   -- 119
    .jmp 853,   -- 120
    .br (.eq (.var "op") (.lit 2)) 131,   -- 121
    .br (.ne (.var "tab") (.lit 0)) 130,   -- 122
    .assign "fdt" (.var "tab"),   -- 123
    .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 124
    .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 125
    .br (.ne (.var "bx") (.lit 0)) 129,   -- 126
    .assign "pt" (.var "tab"),   -- 127
    .jmp 129,   -- 128
    .jmp 130,   -- 129
    .jmp 853,   -- 130
    .br (.eq (.var "op") (.lit 3)) 136,   -- 131
    .br (.eq (.var "tab") (.lit 0)) 135,   -- 132
    .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 133
    .jmp 135,   -- 134
    .jmp 853,   -- 135
    .br (.eq (.var "op") (.lit 4)) 142,   -- 136
    .br (.ne (.var "tab") (.lit 0)) 141,   -- 137
    .assign "pt" (.var "tab"),   -- 138
    .assign "tab" (.lit 0),   -- 139
    .jmp 141,   -- 140
    .jmp 853,   -- 141
    .br (.eq (.var "op") (.lit 5)) 276,   -- 142
    .br (.ne (.var "tab") (.lit 0)) 275,   -- 143
    .choose "nf" (.lit 3),   -- 144
    .assign "nf" (.add (.var "nf") (.lit 1)),   -- 145
    .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 146
    .br (.eq (.var "ok") (.lit 0)) 274,   -- 147
    .assign "fdt" (.var "tab"),   -- 148
    .assign "f" (.var "nf"),   -- 149
    .choose "cloexec" (.lit 2),   -- 150
    .choose "minfd" (.lit 129),   -- 151
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 152
    .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 269,   -- 153
    .assign "l" (.var "fdt"),   -- 154
    .assign "me" .cpu,   -- 155
    .load "self" (Ref.at "current" (.var "me")),   -- 156
    .br .tt 193,   -- 157
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 158
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 162,   -- 159
    .jmp 193,   -- 160
    .jmp 162,   -- 161
    .load "st" (Ref.at "state" (.var "old")),   -- 162
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 166,   -- 163
    .prim "pause",   -- 164
    .jmp 192,   -- 165
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 166
    .prim "preempt_disable",   -- 167
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 168
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 169
    .br (.ne (.var "sv") (.var "tk")) 174,   -- 170
    .prim "pause",   -- 171
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 172
    .jmp 170,   -- 173
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 174
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 175
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 181,   -- 176
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 177
    .prim "preempt_enable",   -- 178
    .jmp 193,   -- 179
    .jmp 192,   -- 180
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 181
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 182
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 183
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 184
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 185
    .load "st2" (Ref.at "state" (.var "self")),   -- 186
    .br (.eq (.var "st2") (.lit 0)) 191,   -- 187
    .prim "pause",   -- 188
    .load "st2" (Ref.at "state" (.var "self")),   -- 189
    .jmp 187,   -- 190
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 191
    .jmp 157,   -- 192
    .assign "i" (.var "minfd"),   -- 193
    .br (.lt (.var "i") (.sym "FD_MAX" 128)) 236,   -- 194
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 195
    .br (.eq (.var "s") (.sym "NULL" 0)) 234,   -- 196
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 197
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 198
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 199
    .load "w" (Ref.at "waiters" (.var "l")),   -- 200
    .br (.eq (.var "w") (.lit 0)) 204,   -- 201
    .jmp 231,   -- 202
    .jmp 204,   -- 203
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 204
    .prim "preempt_disable",   -- 205
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 206
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 207
    .br (.ne (.var "sv") (.var "tk")) 212,   -- 208
    .prim "pause",   -- 209
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 210
    .jmp 208,   -- 211
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 212
    .br (.eq (.var "cnt") (.lit 0)) 216,   -- 213
    .assign "more" (.lit 0),   -- 214
    .jmp 226,   -- 215
    .choose "t" (.lit 5),   -- 216
    .load "m" (Ref.at "onts" (.var "t")),   -- 217
    .br (.ne (.var "m") (.var "l")) 222,   -- 218
    .choose "t" (.lit 5),   -- 219
    .load "m" (Ref.at "onts" (.var "t")),   -- 220
    .jmp 218,   -- 221
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 222
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 223
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 224
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 225
    .br (.eq (.var "more") (.lit 0)) 229,   -- 226
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 227
    .jmp 229,   -- 228
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 229
    .prim "preempt_enable",   -- 230
    .assign "r" (.var "i"),   -- 231
    .jmp 270,   -- 232
    .jmp 234,   -- 233
    .assign "i" (.add (.var "i") (.lit 1)),   -- 234
    .jmp 194,   -- 235
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 236
    .load "w" (Ref.at "waiters" (.var "l")),   -- 237
    .br (.eq (.var "w") (.lit 0)) 241,   -- 238
    .jmp 268,   -- 239
    .jmp 241,   -- 240
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 241
    .prim "preempt_disable",   -- 242
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 243
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 244
    .br (.ne (.var "sv") (.var "tk")) 249,   -- 245
    .prim "pause",   -- 246
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 247
    .jmp 245,   -- 248
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 249
    .br (.eq (.var "cnt") (.lit 0)) 253,   -- 250
    .assign "more" (.lit 0),   -- 251
    .jmp 263,   -- 252
    .choose "t" (.lit 5),   -- 253
    .load "m" (Ref.at "onts" (.var "t")),   -- 254
    .br (.ne (.var "m") (.var "l")) 259,   -- 255
    .choose "t" (.lit 5),   -- 256
    .load "m" (Ref.at "onts" (.var "t")),   -- 257
    .jmp 255,   -- 258
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 259
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 260
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 261
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 262
    .br (.eq (.var "more") (.lit 0)) 266,   -- 263
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 264
    .jmp 266,   -- 265
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 266
    .prim "preempt_enable",   -- 267
    .jmp 270,   -- 268
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 269
    .br (.lt (.var "r") (.sym "FD_MAX" 128)) 272,   -- 270
    .jmp 273,   -- 271
    .assign "pf" (.var "f"),   -- 272
    .jmp 274,   -- 273
    .jmp 275,   -- 274
    .jmp 853,   -- 275
    .br (.eq (.var "op") (.lit 6)) 361,   -- 276
    .br (.ne (.var "tab") (.lit 0)) 360,   -- 277
    .assign "fdt" (.var "tab"),   -- 278
    .choose "fd" (.lit 129),   -- 279
    .assign "f" (.sym "NULL" 0),   -- 280
    .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 358,   -- 281
    .assign "l" (.var "fdt"),   -- 282
    .assign "me" .cpu,   -- 283
    .load "self" (Ref.at "current" (.var "me")),   -- 284
    .br .tt 321,   -- 285
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 286
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 290,   -- 287
    .jmp 321,   -- 288
    .jmp 290,   -- 289
    .load "st" (Ref.at "state" (.var "old")),   -- 290
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 294,   -- 291
    .prim "pause",   -- 292
    .jmp 320,   -- 293
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 294
    .prim "preempt_disable",   -- 295
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 296
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 297
    .br (.ne (.var "sv") (.var "tk")) 302,   -- 298
    .prim "pause",   -- 299
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 300
    .jmp 298,   -- 301
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 302
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 303
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 309,   -- 304
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 305
    .prim "preempt_enable",   -- 306
    .jmp 321,   -- 307
    .jmp 320,   -- 308
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 309
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 310
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 311
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 312
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 313
    .load "st2" (Ref.at "state" (.var "self")),   -- 314
    .br (.eq (.var "st2") (.lit 0)) 319,   -- 315
    .prim "pause",   -- 316
    .load "st2" (Ref.at "state" (.var "self")),   -- 317
    .jmp 315,   -- 318
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 319
    .jmp 285,   -- 320
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 321
    .br (.ne (.var "f") (.sym "NULL" 0)) 325,   -- 322
    .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 323
    .jmp 325,   -- 324
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 325
    .load "w" (Ref.at "waiters" (.var "l")),   -- 326
    .br (.eq (.var "w") (.lit 0)) 330,   -- 327
    .jmp 357,   -- 328
    .jmp 330,   -- 329
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 330
    .prim "preempt_disable",   -- 331
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 332
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 333
    .br (.ne (.var "sv") (.var "tk")) 338,   -- 334
    .prim "pause",   -- 335
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 336
    .jmp 334,   -- 337
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 338
    .br (.eq (.var "cnt") (.lit 0)) 342,   -- 339
    .assign "more" (.lit 0),   -- 340
    .jmp 352,   -- 341
    .choose "t" (.lit 5),   -- 342
    .load "m" (Ref.at "onts" (.var "t")),   -- 343
    .br (.ne (.var "m") (.var "l")) 348,   -- 344
    .choose "t" (.lit 5),   -- 345
    .load "m" (Ref.at "onts" (.var "t")),   -- 346
    .jmp 344,   -- 347
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 348
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 349
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 350
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 351
    .br (.eq (.var "more") (.lit 0)) 355,   -- 352
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 353
    .jmp 355,   -- 354
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 355
    .prim "preempt_enable",   -- 356
    .jmp 358,   -- 357
    .assign "pf" (.var "f"),   -- 358
    .jmp 360,   -- 359
    .jmp 853,   -- 360
    .br (.eq (.var "op") (.lit 7)) 453,   -- 361
    .br (.ne (.var "tab") (.lit 0)) 452,   -- 362
    .assign "fdt" (.var "tab"),   -- 363
    .choose "fd" (.lit 129),   -- 364
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 365
    .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 451,   -- 366
    .assign "l" (.var "fdt"),   -- 367
    .assign "me" .cpu,   -- 368
    .load "self" (Ref.at "current" (.var "me")),   -- 369
    .br .tt 406,   -- 370
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 371
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 375,   -- 372
    .jmp 406,   -- 373
    .jmp 375,   -- 374
    .load "st" (Ref.at "state" (.var "old")),   -- 375
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 379,   -- 376
    .prim "pause",   -- 377
    .jmp 405,   -- 378
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 379
    .prim "preempt_disable",   -- 380
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 381
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 382
    .br (.ne (.var "sv") (.var "tk")) 387,   -- 383
    .prim "pause",   -- 384
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 385
    .jmp 383,   -- 386
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 387
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 388
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 394,   -- 389
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 390
    .prim "preempt_enable",   -- 391
    .jmp 406,   -- 392
    .jmp 405,   -- 393
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 394
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 395
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 396
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 397
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 398
    .load "st2" (Ref.at "state" (.var "self")),   -- 399
    .br (.eq (.var "st2") (.lit 0)) 404,   -- 400
    .prim "pause",   -- 401
    .load "st2" (Ref.at "state" (.var "self")),   -- 402
    .jmp 400,   -- 403
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 404
    .jmp 370,   -- 405
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 406
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.sym "NULL" 0),   -- 407
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 408
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 409
    .load "w" (Ref.at "waiters" (.var "l")),   -- 410
    .br (.eq (.var "w") (.lit 0)) 414,   -- 411
    .jmp 441,   -- 412
    .jmp 414,   -- 413
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 414
    .prim "preempt_disable",   -- 415
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 416
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 417
    .br (.ne (.var "sv") (.var "tk")) 422,   -- 418
    .prim "pause",   -- 419
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 420
    .jmp 418,   -- 421
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 422
    .br (.eq (.var "cnt") (.lit 0)) 426,   -- 423
    .assign "more" (.lit 0),   -- 424
    .jmp 436,   -- 425
    .choose "t" (.lit 5),   -- 426
    .load "m" (Ref.at "onts" (.var "t")),   -- 427
    .br (.ne (.var "m") (.var "l")) 432,   -- 428
    .choose "t" (.lit 5),   -- 429
    .load "m" (Ref.at "onts" (.var "t")),   -- 430
    .jmp 428,   -- 431
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 432
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 433
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 434
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 435
    .br (.eq (.var "more") (.lit 0)) 439,   -- 436
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 437
    .jmp 439,   -- 438
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 439
    .prim "preempt_enable",   -- 440
    .br (.ne (.var "f") (.sym "NULL" 0)) 450,   -- 441
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 442
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 443
    .br (.ne (.var "sn") (.var "ov")) 448,   -- 444
    .assign "ov" (.var "sn"),   -- 445
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 446
    .jmp 444,   -- 447
    .assign "r" (.lit 0),   -- 448
    .jmp 450,   -- 449
    .jmp 451,   -- 450
    .jmp 452,   -- 451
    .jmp 853,   -- 452
    .br (.eq (.var "op") (.lit 8)) 587,   -- 453
    .br (.ne (.var "tab") (.lit 0)) 586,   -- 454
    .assign "fdt" (.var "tab"),   -- 455
    .choose "oldfd" (.lit 129),   -- 456
    .choose "newfd" (.lit 129),   -- 457
    .choose "cloexec" (.lit 2),   -- 458
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 459
    .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 128)) (.lt (.var "newfd") (.sym "FD_MAX" 128))) 585,   -- 460
    .assign "l" (.var "fdt"),   -- 461
    .assign "me" .cpu,   -- 462
    .load "self" (Ref.at "current" (.var "me")),   -- 463
    .br .tt 500,   -- 464
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 465
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 469,   -- 466
    .jmp 500,   -- 467
    .jmp 469,   -- 468
    .load "st" (Ref.at "state" (.var "old")),   -- 469
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 473,   -- 470
    .prim "pause",   -- 471
    .jmp 499,   -- 472
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 473
    .prim "preempt_disable",   -- 474
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 475
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 476
    .br (.ne (.var "sv") (.var "tk")) 481,   -- 477
    .prim "pause",   -- 478
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 479
    .jmp 477,   -- 480
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 481
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 482
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 488,   -- 483
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 484
    .prim "preempt_enable",   -- 485
    .jmp 500,   -- 486
    .jmp 499,   -- 487
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 488
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 489
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 490
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 491
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 492
    .load "st2" (Ref.at "state" (.var "self")),   -- 493
    .br (.eq (.var "st2") (.lit 0)) 498,   -- 494
    .prim "pause",   -- 495
    .load "st2" (Ref.at "state" (.var "self")),   -- 496
    .jmp 494,   -- 497
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 498
    .jmp 464,   -- 499
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "oldfd"))),   -- 500
    .br (.eq (.var "f") (.sym "NULL" 0)) 536,   -- 501
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 502
    .load "w" (Ref.at "waiters" (.var "l")),   -- 503
    .br (.eq (.var "w") (.lit 0)) 507,   -- 504
    .jmp 534,   -- 505
    .jmp 507,   -- 506
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 507
    .prim "preempt_disable",   -- 508
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 509
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 510
    .br (.ne (.var "sv") (.var "tk")) 515,   -- 511
    .prim "pause",   -- 512
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 513
    .jmp 511,   -- 514
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 515
    .br (.eq (.var "cnt") (.lit 0)) 519,   -- 516
    .assign "more" (.lit 0),   -- 517
    .jmp 529,   -- 518
    .choose "t" (.lit 5),   -- 519
    .load "m" (Ref.at "onts" (.var "t")),   -- 520
    .br (.ne (.var "m") (.var "l")) 525,   -- 521
    .choose "t" (.lit 5),   -- 522
    .load "m" (Ref.at "onts" (.var "t")),   -- 523
    .jmp 521,   -- 524
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 525
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 526
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 527
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 528
    .br (.eq (.var "more") (.lit 0)) 532,   -- 529
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 530
    .jmp 532,   -- 531
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 532
    .prim "preempt_enable",   -- 533
    .jmp 585,   -- 534
    .jmp 536,   -- 535
    .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 536
    .br (.ne (.var "of") (.var "f")) 541,   -- 537
    .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 538
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "f"),   -- 539
    .jmp 542,   -- 540
    .assign "of" (.sym "NULL" 0),   -- 541
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "cloexec"),   -- 542
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 543
    .load "w" (Ref.at "waiters" (.var "l")),   -- 544
    .br (.eq (.var "w") (.lit 0)) 548,   -- 545
    .jmp 575,   -- 546
    .jmp 548,   -- 547
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 548
    .prim "preempt_disable",   -- 549
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 550
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 551
    .br (.ne (.var "sv") (.var "tk")) 556,   -- 552
    .prim "pause",   -- 553
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 554
    .jmp 552,   -- 555
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 556
    .br (.eq (.var "cnt") (.lit 0)) 560,   -- 557
    .assign "more" (.lit 0),   -- 558
    .jmp 570,   -- 559
    .choose "t" (.lit 5),   -- 560
    .load "m" (Ref.at "onts" (.var "t")),   -- 561
    .br (.ne (.var "m") (.var "l")) 566,   -- 562
    .choose "t" (.lit 5),   -- 563
    .load "m" (Ref.at "onts" (.var "t")),   -- 564
    .jmp 562,   -- 565
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 566
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 567
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 568
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 569
    .br (.eq (.var "more") (.lit 0)) 573,   -- 570
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 571
    .jmp 573,   -- 572
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 573
    .prim "preempt_enable",   -- 574
    .br (.ne (.var "of") (.sym "NULL" 0)) 583,   -- 575
    .load "ov" (Ref.at "fcnt" (.var "of")),   -- 576
    .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 577
    .br (.ne (.var "sn") (.var "ov")) 582,   -- 578
    .assign "ov" (.var "sn"),   -- 579
    .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 580
    .jmp 578,   -- 581
    .jmp 583,   -- 582
    .assign "r" (.var "newfd"),   -- 583
    .jmp 585,   -- 584
    .jmp 586,   -- 585
    .jmp 853,   -- 586
    .br (.eq (.var "op") (.lit 9)) 671,   -- 587
    .br (.ne (.var "tab") (.lit 0)) 670,   -- 588
    .assign "fdt" (.var "tab"),   -- 589
    .choose "fd" (.lit 129),   -- 590
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 591
    .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 669,   -- 592
    .assign "l" (.var "fdt"),   -- 593
    .assign "me" .cpu,   -- 594
    .load "self" (Ref.at "current" (.var "me")),   -- 595
    .br .tt 632,   -- 596
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 597
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 601,   -- 598
    .jmp 632,   -- 599
    .jmp 601,   -- 600
    .load "st" (Ref.at "state" (.var "old")),   -- 601
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 605,   -- 602
    .prim "pause",   -- 603
    .jmp 631,   -- 604
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 605
    .prim "preempt_disable",   -- 606
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 607
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 608
    .br (.ne (.var "sv") (.var "tk")) 613,   -- 609
    .prim "pause",   -- 610
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 611
    .jmp 609,   -- 612
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 613
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 614
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 620,   -- 615
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 616
    .prim "preempt_enable",   -- 617
    .jmp 632,   -- 618
    .jmp 631,   -- 619
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 620
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 621
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 622
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 623
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 624
    .load "st2" (Ref.at "state" (.var "self")),   -- 625
    .br (.eq (.var "st2") (.lit 0)) 630,   -- 626
    .prim "pause",   -- 627
    .load "st2" (Ref.at "state" (.var "self")),   -- 628
    .jmp 626,   -- 629
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 630
    .jmp 596,   -- 631
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 632
    .br (.ne (.var "f") (.sym "NULL" 0)) 636,   -- 633
    .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 634
    .jmp 636,   -- 635
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 636
    .load "w" (Ref.at "waiters" (.var "l")),   -- 637
    .br (.eq (.var "w") (.lit 0)) 641,   -- 638
    .jmp 668,   -- 639
    .jmp 641,   -- 640
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 641
    .prim "preempt_disable",   -- 642
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 643
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 644
    .br (.ne (.var "sv") (.var "tk")) 649,   -- 645
    .prim "pause",   -- 646
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 647
    .jmp 645,   -- 648
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 649
    .br (.eq (.var "cnt") (.lit 0)) 653,   -- 650
    .assign "more" (.lit 0),   -- 651
    .jmp 663,   -- 652
    .choose "t" (.lit 5),   -- 653
    .load "m" (Ref.at "onts" (.var "t")),   -- 654
    .br (.ne (.var "m") (.var "l")) 659,   -- 655
    .choose "t" (.lit 5),   -- 656
    .load "m" (Ref.at "onts" (.var "t")),   -- 657
    .jmp 655,   -- 658
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 659
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 660
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 661
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 662
    .br (.eq (.var "more") (.lit 0)) 666,   -- 663
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 664
    .jmp 666,   -- 665
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 666
    .prim "preempt_enable",   -- 667
    .jmp 669,   -- 668
    .jmp 670,   -- 669
    .jmp 853,   -- 670
    .br (.eq (.var "op") (.lit 10)) 757,   -- 671
    .br (.ne (.var "tab") (.lit 0)) 756,   -- 672
    .assign "fdt" (.var "tab"),   -- 673
    .choose "fd" (.lit 129),   -- 674
    .choose "on" (.lit 2),   -- 675
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 676
    .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 755,   -- 677
    .assign "l" (.var "fdt"),   -- 678
    .assign "me" .cpu,   -- 679
    .load "self" (Ref.at "current" (.var "me")),   -- 680
    .br .tt 717,   -- 681
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 682
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 686,   -- 683
    .jmp 717,   -- 684
    .jmp 686,   -- 685
    .load "st" (Ref.at "state" (.var "old")),   -- 686
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 690,   -- 687
    .prim "pause",   -- 688
    .jmp 716,   -- 689
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 690
    .prim "preempt_disable",   -- 691
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 692
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 693
    .br (.ne (.var "sv") (.var "tk")) 698,   -- 694
    .prim "pause",   -- 695
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 696
    .jmp 694,   -- 697
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 698
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 699
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 705,   -- 700
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 701
    .prim "preempt_enable",   -- 702
    .jmp 717,   -- 703
    .jmp 716,   -- 704
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 705
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 706
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 707
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 708
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 709
    .load "st2" (Ref.at "state" (.var "self")),   -- 710
    .br (.eq (.var "st2") (.lit 0)) 715,   -- 711
    .prim "pause",   -- 712
    .load "st2" (Ref.at "state" (.var "self")),   -- 713
    .jmp 711,   -- 714
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 715
    .jmp 681,   -- 716
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 717
    .br (.ne (.var "f") (.sym "NULL" 0)) 722,   -- 718
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "on"),   -- 719
    .assign "r" (.lit 0),   -- 720
    .jmp 722,   -- 721
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 722
    .load "w" (Ref.at "waiters" (.var "l")),   -- 723
    .br (.eq (.var "w") (.lit 0)) 727,   -- 724
    .jmp 754,   -- 725
    .jmp 727,   -- 726
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 727
    .prim "preempt_disable",   -- 728
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 729
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 730
    .br (.ne (.var "sv") (.var "tk")) 735,   -- 731
    .prim "pause",   -- 732
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 733
    .jmp 731,   -- 734
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 735
    .br (.eq (.var "cnt") (.lit 0)) 739,   -- 736
    .assign "more" (.lit 0),   -- 737
    .jmp 749,   -- 738
    .choose "t" (.lit 5),   -- 739
    .load "m" (Ref.at "onts" (.var "t")),   -- 740
    .br (.ne (.var "m") (.var "l")) 745,   -- 741
    .choose "t" (.lit 5),   -- 742
    .load "m" (Ref.at "onts" (.var "t")),   -- 743
    .jmp 741,   -- 744
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 745
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 746
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 747
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 748
    .br (.eq (.var "more") (.lit 0)) 752,   -- 749
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 750
    .jmp 752,   -- 751
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 752
    .prim "preempt_enable",   -- 753
    .jmp 755,   -- 754
    .jmp 756,   -- 755
    .jmp 853,   -- 756
    .br (.ne (.var "tab") (.lit 0)) 853,   -- 757
    .assign "fdt" (.var "tab"),   -- 758
    .assign "i" (.lit 0),   -- 759
    .br (.lt (.var "i") (.sym "FD_MAX" 128)) 852,   -- 760
    .assign "l" (.var "fdt"),   -- 761
    .assign "me" .cpu,   -- 762
    .load "self" (Ref.at "current" (.var "me")),   -- 763
    .br .tt 800,   -- 764
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 765
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 769,   -- 766
    .jmp 800,   -- 767
    .jmp 769,   -- 768
    .load "st" (Ref.at "state" (.var "old")),   -- 769
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 773,   -- 770
    .prim "pause",   -- 771
    .jmp 799,   -- 772
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 773
    .prim "preempt_disable",   -- 774
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 775
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 776
    .br (.ne (.var "sv") (.var "tk")) 781,   -- 777
    .prim "pause",   -- 778
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 779
    .jmp 777,   -- 780
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 781
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 782
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 788,   -- 783
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 784
    .prim "preempt_enable",   -- 785
    .jmp 800,   -- 786
    .jmp 799,   -- 787
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 788
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 789
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 790
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 791
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 792
    .load "st2" (Ref.at "state" (.var "self")),   -- 793
    .br (.eq (.var "st2") (.lit 0)) 798,   -- 794
    .prim "pause",   -- 795
    .load "st2" (Ref.at "state" (.var "self")),   -- 796
    .jmp 794,   -- 797
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 798
    .jmp 764,   -- 799
    .assign "f" (.sym "NULL" 0),   -- 800
    .br (.and (.lt (.var "i") (.sym "FD_MAX" 128)) (.eq (.var "f") (.sym "NULL" 0))) 811,   -- 801
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 802
    .load "e" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 803
    .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 809,   -- 804
    .assign "f" (.var "s"),   -- 805
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 806
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 807
    .jmp 809,   -- 808
    .assign "i" (.add (.var "i") (.lit 1)),   -- 809
    .jmp 801,   -- 810
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 811
    .load "w" (Ref.at "waiters" (.var "l")),   -- 812
    .br (.eq (.var "w") (.lit 0)) 816,   -- 813
    .jmp 843,   -- 814
    .jmp 816,   -- 815
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 816
    .prim "preempt_disable",   -- 817
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 818
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 819
    .br (.ne (.var "sv") (.var "tk")) 824,   -- 820
    .prim "pause",   -- 821
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 822
    .jmp 820,   -- 823
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 824
    .br (.eq (.var "cnt") (.lit 0)) 828,   -- 825
    .assign "more" (.lit 0),   -- 826
    .jmp 838,   -- 827
    .choose "t" (.lit 5),   -- 828
    .load "m" (Ref.at "onts" (.var "t")),   -- 829
    .br (.ne (.var "m") (.var "l")) 834,   -- 830
    .choose "t" (.lit 5),   -- 831
    .load "m" (Ref.at "onts" (.var "t")),   -- 832
    .jmp 830,   -- 833
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 834
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 835
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 836
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 837
    .br (.eq (.var "more") (.lit 0)) 841,   -- 838
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 839
    .jmp 841,   -- 840
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 841
    .prim "preempt_enable",   -- 842
    .br (.ne (.var "f") (.sym "NULL" 0)) 851,   -- 843
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 844
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 845
    .br (.ne (.var "sn") (.var "ov")) 850,   -- 846
    .assign "ov" (.var "sn"),   -- 847
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 848
    .jmp 846,   -- 849
    .jmp 851,   -- 850
    .jmp 760,   -- 851
    .jmp 853,   -- 852
    .br (.ne (.var "pt") (.lit 0)) 882,   -- 853
    .assign "fdt" (.var "pt"),   -- 854
    .load "ov" (Ref.at "refs" (.var "fdt")),   -- 855
    .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 856
    .br (.ne (.var "sn") (.var "ov")) 861,   -- 857
    .assign "ov" (.var "sn"),   -- 858
    .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 859
    .jmp 857,   -- 860
    .br (.ne (.var "ov") (.lit 1)) 864,   -- 861
    .jmp 880,   -- 862
    .jmp 864,   -- 863
    .assign "i" (.lit 0),   -- 864
    .br (.lt (.var "i") (.sym "FD_MAX" 128)) 879,   -- 865
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 866
    .br (.ne (.var "f") (.sym "NULL" 0)) 876,   -- 867
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 868
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 869
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 870
    .br (.ne (.var "sn") (.var "ov")) 875,   -- 871
    .assign "ov" (.var "sn"),   -- 872
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 873
    .jmp 871,   -- 874
    .jmp 876,   -- 875
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 876
    .assign "i" (.add (.var "i") (.lit 1)),   -- 877
    .jmp 865,   -- 878
    .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 879
    .assign "pt" (.lit 0),   -- 880
    .jmp 882,   -- 881
    .br (.ne (.var "pf") (.lit 0)) 892,   -- 882
    .assign "f" (.var "pf"),   -- 883
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 884
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 885
    .br (.ne (.var "sn") (.var "ov")) 890,   -- 886
    .assign "ov" (.var "sn"),   -- 887
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 888
    .jmp 886,   -- 889
    .assign "pf" (.lit 0),   -- 890
    .jmp 892,   -- 891
    .jmp 2   -- 892
  ]

set_option maxRecDepth 100000 in
theorem progC_eq : progC = progCL := by decide

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap progA = true := by decide

/-- `simOK`'s test at one concrete pc, over the literals. -/
def simAt (p : Nat) : Bool :=
  match progCL[p]? with
  | some ins => stutterOK rmap p ins || matchOK rmap progAL p ins
  | none => true

/-! The check in chunks of a hundred pcs, each its own kernel
evaluation, so no one of them holds the whole program's terms. -/

set_option maxRecDepth 100000 in
theorem sim_chunk0 : (List.range' 0 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk1 : (List.range' 100 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk2 : (List.range' 200 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk3 : (List.range' 300 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk4 : (List.range' 400 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk5 : (List.range' 500 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk6 : (List.range' 600 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk7 : (List.range' 700 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk8 : (List.range' 800 93).all simAt = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by
  rw [progC_eq, progA_eq]
  unfold simOK
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 893 := by
    have := List.mem_range.1 hp
    have e : progCL.length = 893 := by decide +kernel
    omega
  show simAt p = true
  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  by_cases h0 : p < 100
  · exact List.all_eq_true.1 sim_chunk0 p (hmem 0 100 (by omega) (by omega))
  by_cases h1 : p < 200
  · exact List.all_eq_true.1 sim_chunk1 p (hmem 100 100 (by omega) (by omega))
  by_cases h2 : p < 300
  · exact List.all_eq_true.1 sim_chunk2 p (hmem 200 100 (by omega) (by omega))
  by_cases h3 : p < 400
  · exact List.all_eq_true.1 sim_chunk3 p (hmem 300 100 (by omega) (by omega))
  by_cases h4 : p < 500
  · exact List.all_eq_true.1 sim_chunk4 p (hmem 400 100 (by omega) (by omega))
  by_cases h5 : p < 600
  · exact List.all_eq_true.1 sim_chunk5 p (hmem 500 100 (by omega) (by omega))
  by_cases h6 : p < 700
  · exact List.all_eq_true.1 sim_chunk6 p (hmem 600 100 (by omega) (by omega))
  by_cases h7 : p < 800
  · exact List.all_eq_true.1 sim_chunk7 p (hmem 700 100 (by omega) (by omega))
  · exact List.all_eq_true.1 sim_chunk8 p (hmem 800 93 (by omega) (by omega))

/-! ## The theorems, read off the concrete program

A concrete CPU is read through the pc map (`rmap.abs`): its role, and so
the references it holds, are those of the abstract pc it stands at. -/

/-- The roles read kept locals only, so the projection does not move
them: by computation (a `simp` would rewrite the conditions and not
their instances). -/
theorem heldF_proj (c : Cpu) : heldF (rmap.proj c) = heldF c := rfl
theorem heldT_proj (c : Cpu) : heldT (rmap.proj c) = heldT c := rfl
theorem stake_proj (c : Cpu) (t : Nat) : stake (rmap.proj c) t ↔ stake c t := Iff.rfl
theorem tearing_proj (c : Cpu) : tearing (rmap.proj c) ↔ tearing c := Iff.rfl

/-- Every state the C reaches is, through the map, one the proof covers. -/
theorem refines {s : Sys n} (h : Reach progC (init n) s) :
    ∃ s', Inv s' ∧ (∀ w i, rmap.keepW w = true → s.g w i = s'.g w i) ∧
      ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  exact ⟨s', inv_reach hr, fun w i hw => refines_word rmap he hw i,
    fun c => congrArg (fun t => t.cpu c) he⟩

theorem refines_local' {s s' : Sys n} (hc : ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c)) (c : Fin n)
    (x : String) (hx : rmap.keepL x = true) : (s.cpu c).l x = (s'.cpu c).l x := by
  have := congrArg (fun q => q.l x) (hc c)
  simpa [RMap.abs, RMap.proj, RMap.locals, hx] using this

theorem slots_eq {s s' : Sys n} (hw : ∀ w i, rmap.keepW w = true → s.g w i = s'.g w i) (x : Nat) :
    countBelow s.g "slot" x SB = countBelow s'.g "slot" x SB :=
  countBelow_congr SB (fun j _ => hw "slot" j rfl)

/-- The open-file count, as the C has it: a file's count is the number
of descriptor slots naming it across every table, shared or copied,
plus the references the CPUs hold (in an operation, or the caller's). -/
theorem open_file_count {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "fcnt" x = countBelow s.g "slot" x SB + cpuSum s.cpu (fun c => (heldF (rmap.abs c)).count x) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hw "fcnt" x rfl, slots_eq hw x, hi.fcount x hx]
  congr 1
  exact (cpuSum_congr (fun c => by simp only [hc c, heldF_proj])).symm

/-- A file is freed exactly when the last reference goes: with its
count at zero no slot names it and no CPU holds it. -/
theorem freed_unnamed {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "fcnt" x = 0) :
    (∀ j, j < SB → s.g "slot" j ≠ x) ∧ ∀ c, x ∉ heldF (rmap.abs (s.cpu c)) := by
  have e := open_file_count h x hx
  refine ⟨fun j hj hs => ?_, fun c hm => ?_⟩
  · have := countBelow_pos s.g "slot" x SB j hj hs; omega
  · have h1 := cpuSum_ge s.cpu (fun c => (heldF (rmap.abs c)).count x) c
    have h2 : 1 ≤ (heldF (rmap.abs (s.cpu c))).count x := count_pos_of_mem hm
    omega

/-- While a slot names a file, the file is not freed. -/
theorem named_live {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x) (j : Nat) (hj : j < SB)
    (hs : s.g "slot" j = x) : 1 ≤ s.g "fcnt" x := by
  have e := open_file_count h x hx
  have := countBelow_pos s.g "slot" x SB j hj hs; omega

/-- The share count: a table's count is the shares held, and the one in
the test's mailbox. -/
theorem table_count {s : Sys n} (h : Reach progC (init n) s) (t : Nat) (ht : 1 ≤ t) :
    s.g "refs" t = (if s.g "box" 0 = t then 1 else 0) + cpuSum s.cpu (fun c => (heldT (rmap.abs c)).count t) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hw "refs" t rfl, hw "box" 0 rfl, hi.tcount t ht]
  congr 1
  exact (cpuSum_congr (fun c => by simp only [hc c, heldT_proj])).symm

/-- The last put closes the table alone: while a CPU closes it (with no
lock), no other CPU holds a share of it, has a stake in it (its lock, a
copy into it, its allocation), or can take it from the mailbox. -/
theorem teardown_alone {s : Sys n} (h : Reach progC (init n) s) (c : Fin n) (t : Nat)
    (ht : tearing (rmap.abs (s.cpu c))) (et : (s.cpu c).l "fdt" = t) :
    s.g "box" 0 ≠ t ∧ ∀ c', c' ≠ c →
      (heldT (rmap.abs (s.cpu c'))).count t = 0 ∧ ¬ stake (rmap.abs (s.cpu c')) t := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hc c, tearing_proj] at ht
  have et' : (s'.cpu c).l "fdt" = t := by
    have := congrArg (fun q => q.l "fdt") (hc c)
    simp [RMap.abs, RMap.proj, RMap.locals, rmap] at this; rw [← this]; exact et
  have h1 : 1 ≤ t := (hi.stake_live c (et' ▸ stake_tear ht)).1
  have r0 := ((hi.glob c).tdTop ht).1
  rw [et'] at r0
  have e := hi.tcount t h1
  refine ⟨fun hb => ?_, fun c' hne => ⟨?_, fun hs => ?_⟩⟩
  · rw [hw "box" 0 rfl] at hb; simp [hb] at e; omega
  · rw [hc c', heldT_proj]
    have := cpuSum_ge s'.cpu (fun c => (heldT c).count t) c'
    omega
  · rw [hc c', stake_proj] at hs
    exact hi.excl c c' t (Ne.symm hne) (et' ▸ stake_tear ht) hs

/-- Every file_get is of a file not freed: at the three gets (copy,
lookup, dup2) the file is the one the slot under the lock names. -/
theorem get_live {s : Sys n} (h : Reach progC (init n) s) (c : Fin n)
    (hp : (rmap.abs (s.cpu c)).pc = 44 ∨ (rmap.abs (s.cpu c)).pc = 140 ∨ (rmap.abs (s.cpu c)).pc = 202)
    (hf : (s.cpu c).l "f" ≠ 0) : 1 ≤ s.g "fcnt" ((s.cpu c).l "f") := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  have hl := hi.loc c
  have hg := hi.glob c
  have ef : (s.cpu c).l "f" = (s'.cpu c).l "f" := refines_local' hc c "f" rfl
  rw [hc c] at hp
  simp only [RMap.proj] at hp
  rw [ef, hw "fcnt" _ rfl]
  rw [ef] at hf
  have e := hi.fcount ((s'.cpu c).l "f") (by omega)
  have key : ∃ j, j < SB ∧ s'.g "slot" j = (s'.cpu c).l "f" := by
    rcases hp with hp | hp | hp
    · exact ⟨_, by have := hl.bSrc; have := hl.iCp2 (by omega); unfold SB FDMAX; unfold NT at *; omega,
        hg.cpSrc (by omega)⟩
    · exact ⟨_, by have := hl.bFdt; have := hl.fdLu (by omega); unfold SB FDMAX; unfold NT at *; omega,
        hg.luF (by omega)⟩
    · exact ⟨_, by have := hl.bFdt; have := (hl.fdDp (by omega)).1; unfold SB FDMAX; unfold NT at *; omega,
        hg.dpF (by omega)⟩
  obtain ⟨j, hj, hs⟩ := key
  have := countBelow_pos s'.g "slot" _ SB j hj hs; omega

/-- info: 'Files.Fd.open_file_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_file_count
/-- info: 'Files.Fd.freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed
/-- info: 'Files.Fd.table_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table_count
/-- info: 'Files.Fd.teardown_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms teardown_alone
/-- info: 'Files.Fd.get_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_live

end Files.Fd
