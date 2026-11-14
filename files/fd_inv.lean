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
model/Refine.lean, and the theorems read off it: the counts
(open_file_count, freed_unnamed, named_live, table_count,
teardown_alone, get_live) and the reserved slots (reserved_empty,
reserved_count, reserved_alone, handout_unreserved, reserved_unseen).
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
  by_cases h11 : (s.cpu k).pc < 360
  · exact inv_step_w11 s k v h (by omega) h11
  by_cases h12 : (s.cpu k).pc < 390
  · exact inv_step_w12 s k v h (by omega) h12
  by_cases h13 : (s.cpu k).pc < 420
  · exact inv_step_w13 s k v h (by omega) h13
  by_cases h14 : (s.cpu k).pc < 450
  · exact inv_step_w14 s k v h (by omega) h14
  · exact inv_step_w15 s k v h (by omega)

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
   101, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110,
   110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110,
   110, 110, 110, 110, 111, 112, 113, 114, 115, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116,
   116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116,
   116, 116, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132,
   133, 134, 135, 136, 138, 138, 138, 138, 138, 138, 133, 134, 134, 134, 134, 134, 134, 134, 134,
   135, 136, 136, 136, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 139, 140,
   141, 142, 143, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144,
   144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 145, 146, 147,
   148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 162, 162, 162, 162, 162, 162,
   157, 158, 158, 158, 158, 158, 158, 158, 158, 159, 160, 160, 160, 162, 162, 162, 162, 162, 162,
   162, 162, 162, 162, 162, 162, 162, 163, 164, 165, 166, 167, 167, 167, 167, 167, 167, 167, 167,
   167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167,
   167, 167, 167, 167, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181,
   182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 195, 195, 195, 195, 195, 195, 190,
   191, 191, 191, 191, 191, 191, 191, 191, 192, 193, 193, 193, 195, 195, 195, 195, 195, 195, 195,
   195, 195, 195, 195, 195, 195, 196, 197, 198, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199,
   199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199,
   199, 199, 199, 200, 201, 202, 203, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204,
   204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204,
   204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 215, 215, 215, 215, 215, 215, 215,
   215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215,
   215, 215, 215, 215, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229,
   230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 241, 241, 241, 241, 241, 241, 236, 237, 237,
   237, 237, 237, 237, 237, 237, 238, 239, 239, 239, 241, 241, 241, 241, 241, 241, 241, 241, 241,
   241, 241, 241, 241, 242, 243, 244, 245, 246, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247,
   247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247,
   247, 247, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263,
   265, 265, 265, 265, 265, 265, 260, 261, 261, 261, 261, 261, 261, 261, 261, 262, 263, 263, 263,
   265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265, 266, 267, 268, 269, 270, 271,
   272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272,
   272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 273, 274, 275, 276, 277, 278,
   279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 290, 290, 290, 290, 290, 290, 285, 286, 286,
   286, 286, 286, 286, 286, 286, 287, 288, 288, 288, 290, 290, 290, 290, 290, 290, 290, 290, 290,
   290, 290, 290, 290, 291, 292, 293, 294, 295, 296, 297, 298, 298, 298, 298, 298, 298, 298, 298,
   298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298,
   298, 298, 298, 298, 298, 299, 300, 301, 302, 303, 304, 304, 304, 304, 304, 304, 304, 304, 304,
   304, 304, 304, 304, 304, 304, 304, 304, 304, 304, 304, 304, 304, 304, 304, 304, 304, 304, 304,
   304, 304, 304, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319,
   321, 321, 321, 321, 321, 321, 316, 317, 317, 317, 317, 317, 317, 317, 317, 318, 319, 319, 319,
   321, 321, 321, 321, 321, 321, 321, 321, 321, 321, 321, 321, 321, 322, 323, 324, 325, 326, 327,
   328, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329,
   329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 329, 330, 331, 332, 333, 334,
   335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335,
   335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 336, 337, 338, 339, 340, 341,
   342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 361,
   361, 361, 361, 361, 361, 356, 357, 357, 357, 357, 357, 357, 357, 357, 358, 359, 359, 359, 361,
   361, 361, 361, 361, 361, 361, 361, 361, 361, 361, 361, 361, 362, 363, 364, 365, 366, 366, 366,
   366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 366,
   366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 367, 368, 369, 370, 371, 372, 373, 375, 375,
   375, 375, 375, 375, 370, 371, 371, 371, 371, 371, 371, 371, 371, 372, 373, 373, 373, 375, 375,
   375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 376, 377, 378, 378, 378, 378, 378, 378,
   378, 378, 378, 378, 378, 378, 378, 378, 378, 378, 378, 378, 378, 378, 378, 378, 378, 378, 378,
   378, 378, 378, 378, 378, 378, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390,
   391, 392, 393, 394, 396, 396, 396, 396, 396, 396, 391, 392, 392, 392, 392, 392, 392, 392, 392,
   393, 394, 394, 394, 396, 396, 396, 396, 396, 396, 396, 396, 396, 396, 396, 396, 396, 397, 398,
   399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 409, 409, 409, 409, 409, 409, 409, 409,
   409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409,
   409, 409, 409, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424,
   425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443,
   444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458]

#guard phiOf (test acquire release) (test absAcquire absRelease) 0 == phiTable

/-- The words and locals the abstract program has: the client's, and
the lock's interface (`owner`, `current`, `me`, `self`, `old`). -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "slot" || w == "cloex" || w == "refs" ||
                      w == "fcnt" || w == "tlive" || w == "box" || w == "resv"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" || x == "tab" ||
                      x == "nt" || x == "ok" || x == "src" || x == "i" || x == "f" || x == "e" ||
                      x == "bx" || x == "pt" || x == "fdt" || x == "nf" || x == "cloexec" ||
                      x == "minfd" || x == "r" || x == "s" || x == "fd" || x == "oldfd" ||
                      x == "newfd" || x == "of" || x == "on" || x == "pf" || x == "ov" || x == "sn" ||
                      x == "rv" || x == "ra" || x == "rb" || x == "two" || x == "go"
    φ := fun p => phiTable.getD p 459 }

/-- The concrete program as a literal, so the check below reads it
rather than compiling it at every instruction. -/
def progCL : List Instr :=
  [
    .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
    .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
    .br .tt 1346,   -- 2
    .choose "op" (.lit 13),   -- 3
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
    .jmp 1306,   -- 16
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
    .jmp 1306,   -- 120
    .br (.eq (.var "op") (.lit 2)) 131,   -- 121
    .br (.ne (.var "tab") (.lit 0)) 130,   -- 122
    .assign "fdt" (.var "tab"),   -- 123
    .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 124
    .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 125
    .br (.ne (.var "bx") (.lit 0)) 129,   -- 126
    .assign "pt" (.var "tab"),   -- 127
    .jmp 129,   -- 128
    .jmp 130,   -- 129
    .jmp 1306,   -- 130
    .br (.eq (.var "op") (.lit 3)) 136,   -- 131
    .br (.eq (.var "tab") (.lit 0)) 135,   -- 132
    .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 133
    .jmp 135,   -- 134
    .jmp 1306,   -- 135
    .br (.eq (.var "op") (.lit 4)) 142,   -- 136
    .br (.ne (.var "tab") (.lit 0)) 141,   -- 137
    .assign "pt" (.var "tab"),   -- 138
    .assign "tab" (.lit 0),   -- 139
    .jmp 141,   -- 140
    .jmp 1306,   -- 141
    .br (.eq (.var "op") (.lit 5)) 277,   -- 142
    .br (.ne (.var "tab") (.lit 0)) 276,   -- 143
    .choose "nf" (.lit 3),   -- 144
    .assign "nf" (.add (.var "nf") (.lit 1)),   -- 145
    .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 146
    .br (.eq (.var "ok") (.lit 0)) 275,   -- 147
    .assign "fdt" (.var "tab"),   -- 148
    .assign "f" (.var "nf"),   -- 149
    .choose "cloexec" (.lit 2),   -- 150
    .choose "minfd" (.lit 129),   -- 151
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 152
    .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 270,   -- 153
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
    .br (.lt (.var "i") (.sym "FD_MAX" 128)) 237,   -- 194
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 195
    .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 196
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 235,   -- 197
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 198
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 199
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 200
    .load "w" (Ref.at "waiters" (.var "l")),   -- 201
    .br (.eq (.var "w") (.lit 0)) 205,   -- 202
    .jmp 232,   -- 203
    .jmp 205,   -- 204
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 205
    .prim "preempt_disable",   -- 206
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 207
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 208
    .br (.ne (.var "sv") (.var "tk")) 213,   -- 209
    .prim "pause",   -- 210
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 211
    .jmp 209,   -- 212
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 213
    .br (.eq (.var "cnt") (.lit 0)) 217,   -- 214
    .assign "more" (.lit 0),   -- 215
    .jmp 227,   -- 216
    .choose "t" (.lit 5),   -- 217
    .load "m" (Ref.at "onts" (.var "t")),   -- 218
    .br (.ne (.var "m") (.var "l")) 223,   -- 219
    .choose "t" (.lit 5),   -- 220
    .load "m" (Ref.at "onts" (.var "t")),   -- 221
    .jmp 219,   -- 222
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 223
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 224
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 225
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 226
    .br (.eq (.var "more") (.lit 0)) 230,   -- 227
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 228
    .jmp 230,   -- 229
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 230
    .prim "preempt_enable",   -- 231
    .assign "r" (.var "i"),   -- 232
    .jmp 271,   -- 233
    .jmp 235,   -- 234
    .assign "i" (.add (.var "i") (.lit 1)),   -- 235
    .jmp 194,   -- 236
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 237
    .load "w" (Ref.at "waiters" (.var "l")),   -- 238
    .br (.eq (.var "w") (.lit 0)) 242,   -- 239
    .jmp 269,   -- 240
    .jmp 242,   -- 241
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 242
    .prim "preempt_disable",   -- 243
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 244
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 245
    .br (.ne (.var "sv") (.var "tk")) 250,   -- 246
    .prim "pause",   -- 247
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 248
    .jmp 246,   -- 249
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 250
    .br (.eq (.var "cnt") (.lit 0)) 254,   -- 251
    .assign "more" (.lit 0),   -- 252
    .jmp 264,   -- 253
    .choose "t" (.lit 5),   -- 254
    .load "m" (Ref.at "onts" (.var "t")),   -- 255
    .br (.ne (.var "m") (.var "l")) 260,   -- 256
    .choose "t" (.lit 5),   -- 257
    .load "m" (Ref.at "onts" (.var "t")),   -- 258
    .jmp 256,   -- 259
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 260
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 261
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 262
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 263
    .br (.eq (.var "more") (.lit 0)) 267,   -- 264
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 265
    .jmp 267,   -- 266
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 267
    .prim "preempt_enable",   -- 268
    .jmp 271,   -- 269
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 270
    .br (.lt (.var "r") (.sym "FD_MAX" 128)) 273,   -- 271
    .jmp 274,   -- 272
    .assign "pf" (.var "f"),   -- 273
    .jmp 275,   -- 274
    .jmp 276,   -- 275
    .jmp 1306,   -- 276
    .br (.eq (.var "op") (.lit 6)) 362,   -- 277
    .br (.ne (.var "tab") (.lit 0)) 361,   -- 278
    .assign "fdt" (.var "tab"),   -- 279
    .choose "fd" (.lit 129),   -- 280
    .assign "f" (.sym "NULL" 0),   -- 281
    .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 359,   -- 282
    .assign "l" (.var "fdt"),   -- 283
    .assign "me" .cpu,   -- 284
    .load "self" (Ref.at "current" (.var "me")),   -- 285
    .br .tt 322,   -- 286
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 287
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 291,   -- 288
    .jmp 322,   -- 289
    .jmp 291,   -- 290
    .load "st" (Ref.at "state" (.var "old")),   -- 291
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 295,   -- 292
    .prim "pause",   -- 293
    .jmp 321,   -- 294
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 295
    .prim "preempt_disable",   -- 296
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 297
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 298
    .br (.ne (.var "sv") (.var "tk")) 303,   -- 299
    .prim "pause",   -- 300
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 301
    .jmp 299,   -- 302
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 303
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 304
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 310,   -- 305
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 306
    .prim "preempt_enable",   -- 307
    .jmp 322,   -- 308
    .jmp 321,   -- 309
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 310
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 311
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 312
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 313
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 314
    .load "st2" (Ref.at "state" (.var "self")),   -- 315
    .br (.eq (.var "st2") (.lit 0)) 320,   -- 316
    .prim "pause",   -- 317
    .load "st2" (Ref.at "state" (.var "self")),   -- 318
    .jmp 316,   -- 319
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 320
    .jmp 286,   -- 321
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 322
    .br (.ne (.var "f") (.sym "NULL" 0)) 326,   -- 323
    .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 324
    .jmp 326,   -- 325
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 326
    .load "w" (Ref.at "waiters" (.var "l")),   -- 327
    .br (.eq (.var "w") (.lit 0)) 331,   -- 328
    .jmp 358,   -- 329
    .jmp 331,   -- 330
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 331
    .prim "preempt_disable",   -- 332
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 333
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 334
    .br (.ne (.var "sv") (.var "tk")) 339,   -- 335
    .prim "pause",   -- 336
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 337
    .jmp 335,   -- 338
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 339
    .br (.eq (.var "cnt") (.lit 0)) 343,   -- 340
    .assign "more" (.lit 0),   -- 341
    .jmp 353,   -- 342
    .choose "t" (.lit 5),   -- 343
    .load "m" (Ref.at "onts" (.var "t")),   -- 344
    .br (.ne (.var "m") (.var "l")) 349,   -- 345
    .choose "t" (.lit 5),   -- 346
    .load "m" (Ref.at "onts" (.var "t")),   -- 347
    .jmp 345,   -- 348
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 349
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 350
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 351
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 352
    .br (.eq (.var "more") (.lit 0)) 356,   -- 353
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 354
    .jmp 356,   -- 355
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 356
    .prim "preempt_enable",   -- 357
    .jmp 359,   -- 358
    .assign "pf" (.var "f"),   -- 359
    .jmp 361,   -- 360
    .jmp 1306,   -- 361
    .br (.eq (.var "op") (.lit 7)) 454,   -- 362
    .br (.ne (.var "tab") (.lit 0)) 453,   -- 363
    .assign "fdt" (.var "tab"),   -- 364
    .choose "fd" (.lit 129),   -- 365
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 366
    .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 452,   -- 367
    .assign "l" (.var "fdt"),   -- 368
    .assign "me" .cpu,   -- 369
    .load "self" (Ref.at "current" (.var "me")),   -- 370
    .br .tt 407,   -- 371
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 372
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 376,   -- 373
    .jmp 407,   -- 374
    .jmp 376,   -- 375
    .load "st" (Ref.at "state" (.var "old")),   -- 376
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 380,   -- 377
    .prim "pause",   -- 378
    .jmp 406,   -- 379
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 380
    .prim "preempt_disable",   -- 381
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 382
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 383
    .br (.ne (.var "sv") (.var "tk")) 388,   -- 384
    .prim "pause",   -- 385
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 386
    .jmp 384,   -- 387
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 388
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 389
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 395,   -- 390
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 391
    .prim "preempt_enable",   -- 392
    .jmp 407,   -- 393
    .jmp 406,   -- 394
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 395
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 396
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 397
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 398
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 399
    .load "st2" (Ref.at "state" (.var "self")),   -- 400
    .br (.eq (.var "st2") (.lit 0)) 405,   -- 401
    .prim "pause",   -- 402
    .load "st2" (Ref.at "state" (.var "self")),   -- 403
    .jmp 401,   -- 404
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 405
    .jmp 371,   -- 406
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 407
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.sym "NULL" 0),   -- 408
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 409
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 410
    .load "w" (Ref.at "waiters" (.var "l")),   -- 411
    .br (.eq (.var "w") (.lit 0)) 415,   -- 412
    .jmp 442,   -- 413
    .jmp 415,   -- 414
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 415
    .prim "preempt_disable",   -- 416
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 417
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 418
    .br (.ne (.var "sv") (.var "tk")) 423,   -- 419
    .prim "pause",   -- 420
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 421
    .jmp 419,   -- 422
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 423
    .br (.eq (.var "cnt") (.lit 0)) 427,   -- 424
    .assign "more" (.lit 0),   -- 425
    .jmp 437,   -- 426
    .choose "t" (.lit 5),   -- 427
    .load "m" (Ref.at "onts" (.var "t")),   -- 428
    .br (.ne (.var "m") (.var "l")) 433,   -- 429
    .choose "t" (.lit 5),   -- 430
    .load "m" (Ref.at "onts" (.var "t")),   -- 431
    .jmp 429,   -- 432
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 433
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 434
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 435
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 436
    .br (.eq (.var "more") (.lit 0)) 440,   -- 437
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 438
    .jmp 440,   -- 439
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 440
    .prim "preempt_enable",   -- 441
    .br (.ne (.var "f") (.sym "NULL" 0)) 451,   -- 442
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 443
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 444
    .br (.ne (.var "sn") (.var "ov")) 449,   -- 445
    .assign "ov" (.var "sn"),   -- 446
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 447
    .jmp 445,   -- 448
    .assign "r" (.lit 0),   -- 449
    .jmp 451,   -- 450
    .jmp 452,   -- 451
    .jmp 453,   -- 452
    .jmp 1306,   -- 453
    .br (.eq (.var "op") (.lit 8)) 625,   -- 454
    .br (.ne (.var "tab") (.lit 0)) 624,   -- 455
    .assign "fdt" (.var "tab"),   -- 456
    .choose "oldfd" (.lit 129),   -- 457
    .choose "newfd" (.lit 129),   -- 458
    .choose "cloexec" (.lit 2),   -- 459
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 460
    .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 128)) (.lt (.var "newfd") (.sym "FD_MAX" 128))) 623,   -- 461
    .assign "l" (.var "fdt"),   -- 462
    .assign "me" .cpu,   -- 463
    .load "self" (Ref.at "current" (.var "me")),   -- 464
    .br .tt 501,   -- 465
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 466
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 470,   -- 467
    .jmp 501,   -- 468
    .jmp 470,   -- 469
    .load "st" (Ref.at "state" (.var "old")),   -- 470
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 474,   -- 471
    .prim "pause",   -- 472
    .jmp 500,   -- 473
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 474
    .prim "preempt_disable",   -- 475
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 476
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 477
    .br (.ne (.var "sv") (.var "tk")) 482,   -- 478
    .prim "pause",   -- 479
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 480
    .jmp 478,   -- 481
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 482
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 483
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 489,   -- 484
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 485
    .prim "preempt_enable",   -- 486
    .jmp 501,   -- 487
    .jmp 500,   -- 488
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 489
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 490
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 491
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 492
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 493
    .load "st2" (Ref.at "state" (.var "self")),   -- 494
    .br (.eq (.var "st2") (.lit 0)) 499,   -- 495
    .prim "pause",   -- 496
    .load "st2" (Ref.at "state" (.var "self")),   -- 497
    .jmp 495,   -- 498
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 499
    .jmp 465,   -- 500
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "oldfd"))),   -- 501
    .br (.eq (.var "f") (.sym "NULL" 0)) 537,   -- 502
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 503
    .load "w" (Ref.at "waiters" (.var "l")),   -- 504
    .br (.eq (.var "w") (.lit 0)) 508,   -- 505
    .jmp 535,   -- 506
    .jmp 508,   -- 507
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 508
    .prim "preempt_disable",   -- 509
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 510
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 511
    .br (.ne (.var "sv") (.var "tk")) 516,   -- 512
    .prim "pause",   -- 513
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 514
    .jmp 512,   -- 515
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 516
    .br (.eq (.var "cnt") (.lit 0)) 520,   -- 517
    .assign "more" (.lit 0),   -- 518
    .jmp 530,   -- 519
    .choose "t" (.lit 5),   -- 520
    .load "m" (Ref.at "onts" (.var "t")),   -- 521
    .br (.ne (.var "m") (.var "l")) 526,   -- 522
    .choose "t" (.lit 5),   -- 523
    .load "m" (Ref.at "onts" (.var "t")),   -- 524
    .jmp 522,   -- 525
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 526
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 527
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 528
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 529
    .br (.eq (.var "more") (.lit 0)) 533,   -- 530
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 531
    .jmp 533,   -- 532
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 533
    .prim "preempt_enable",   -- 534
    .jmp 623,   -- 535
    .jmp 537,   -- 536
    .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 537
    .br (.ne (.var "rv") (.lit 0)) 574,   -- 538
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 539
    .load "w" (Ref.at "waiters" (.var "l")),   -- 540
    .br (.eq (.var "w") (.lit 0)) 544,   -- 541
    .jmp 571,   -- 542
    .jmp 544,   -- 543
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 544
    .prim "preempt_disable",   -- 545
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 546
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 547
    .br (.ne (.var "sv") (.var "tk")) 552,   -- 548
    .prim "pause",   -- 549
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 550
    .jmp 548,   -- 551
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 552
    .br (.eq (.var "cnt") (.lit 0)) 556,   -- 553
    .assign "more" (.lit 0),   -- 554
    .jmp 566,   -- 555
    .choose "t" (.lit 5),   -- 556
    .load "m" (Ref.at "onts" (.var "t")),   -- 557
    .br (.ne (.var "m") (.var "l")) 562,   -- 558
    .choose "t" (.lit 5),   -- 559
    .load "m" (Ref.at "onts" (.var "t")),   -- 560
    .jmp 558,   -- 561
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 562
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 563
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 564
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 565
    .br (.eq (.var "more") (.lit 0)) 569,   -- 566
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 567
    .jmp 569,   -- 568
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 569
    .prim "preempt_enable",   -- 570
    .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 571
    .jmp 623,   -- 572
    .jmp 574,   -- 573
    .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 574
    .br (.ne (.var "of") (.var "f")) 579,   -- 575
    .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 576
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "f"),   -- 577
    .jmp 580,   -- 578
    .assign "of" (.sym "NULL" 0),   -- 579
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "cloexec"),   -- 580
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 581
    .load "w" (Ref.at "waiters" (.var "l")),   -- 582
    .br (.eq (.var "w") (.lit 0)) 586,   -- 583
    .jmp 613,   -- 584
    .jmp 586,   -- 585
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 586
    .prim "preempt_disable",   -- 587
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 588
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 589
    .br (.ne (.var "sv") (.var "tk")) 594,   -- 590
    .prim "pause",   -- 591
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 592
    .jmp 590,   -- 593
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 594
    .br (.eq (.var "cnt") (.lit 0)) 598,   -- 595
    .assign "more" (.lit 0),   -- 596
    .jmp 608,   -- 597
    .choose "t" (.lit 5),   -- 598
    .load "m" (Ref.at "onts" (.var "t")),   -- 599
    .br (.ne (.var "m") (.var "l")) 604,   -- 600
    .choose "t" (.lit 5),   -- 601
    .load "m" (Ref.at "onts" (.var "t")),   -- 602
    .jmp 600,   -- 603
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 604
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 605
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 606
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 607
    .br (.eq (.var "more") (.lit 0)) 611,   -- 608
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 609
    .jmp 611,   -- 610
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 611
    .prim "preempt_enable",   -- 612
    .br (.ne (.var "of") (.sym "NULL" 0)) 621,   -- 613
    .load "ov" (Ref.at "fcnt" (.var "of")),   -- 614
    .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 615
    .br (.ne (.var "sn") (.var "ov")) 620,   -- 616
    .assign "ov" (.var "sn"),   -- 617
    .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 618
    .jmp 616,   -- 619
    .jmp 621,   -- 620
    .assign "r" (.var "newfd"),   -- 621
    .jmp 623,   -- 622
    .jmp 624,   -- 623
    .jmp 1306,   -- 624
    .br (.eq (.var "op") (.lit 9)) 709,   -- 625
    .br (.ne (.var "tab") (.lit 0)) 708,   -- 626
    .assign "fdt" (.var "tab"),   -- 627
    .choose "fd" (.lit 129),   -- 628
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 629
    .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 707,   -- 630
    .assign "l" (.var "fdt"),   -- 631
    .assign "me" .cpu,   -- 632
    .load "self" (Ref.at "current" (.var "me")),   -- 633
    .br .tt 670,   -- 634
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 635
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 639,   -- 636
    .jmp 670,   -- 637
    .jmp 639,   -- 638
    .load "st" (Ref.at "state" (.var "old")),   -- 639
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 643,   -- 640
    .prim "pause",   -- 641
    .jmp 669,   -- 642
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 643
    .prim "preempt_disable",   -- 644
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 645
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 646
    .br (.ne (.var "sv") (.var "tk")) 651,   -- 647
    .prim "pause",   -- 648
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 649
    .jmp 647,   -- 650
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 651
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 652
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 658,   -- 653
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 654
    .prim "preempt_enable",   -- 655
    .jmp 670,   -- 656
    .jmp 669,   -- 657
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 658
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 659
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 660
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 661
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 662
    .load "st2" (Ref.at "state" (.var "self")),   -- 663
    .br (.eq (.var "st2") (.lit 0)) 668,   -- 664
    .prim "pause",   -- 665
    .load "st2" (Ref.at "state" (.var "self")),   -- 666
    .jmp 664,   -- 667
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 668
    .jmp 634,   -- 669
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 670
    .br (.ne (.var "f") (.sym "NULL" 0)) 674,   -- 671
    .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 672
    .jmp 674,   -- 673
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 674
    .load "w" (Ref.at "waiters" (.var "l")),   -- 675
    .br (.eq (.var "w") (.lit 0)) 679,   -- 676
    .jmp 706,   -- 677
    .jmp 679,   -- 678
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 679
    .prim "preempt_disable",   -- 680
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 681
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 682
    .br (.ne (.var "sv") (.var "tk")) 687,   -- 683
    .prim "pause",   -- 684
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 685
    .jmp 683,   -- 686
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 687
    .br (.eq (.var "cnt") (.lit 0)) 691,   -- 688
    .assign "more" (.lit 0),   -- 689
    .jmp 701,   -- 690
    .choose "t" (.lit 5),   -- 691
    .load "m" (Ref.at "onts" (.var "t")),   -- 692
    .br (.ne (.var "m") (.var "l")) 697,   -- 693
    .choose "t" (.lit 5),   -- 694
    .load "m" (Ref.at "onts" (.var "t")),   -- 695
    .jmp 693,   -- 696
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 697
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 698
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 699
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 700
    .br (.eq (.var "more") (.lit 0)) 704,   -- 701
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 702
    .jmp 704,   -- 703
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 704
    .prim "preempt_enable",   -- 705
    .jmp 707,   -- 706
    .jmp 708,   -- 707
    .jmp 1306,   -- 708
    .br (.eq (.var "op") (.lit 10)) 795,   -- 709
    .br (.ne (.var "tab") (.lit 0)) 794,   -- 710
    .assign "fdt" (.var "tab"),   -- 711
    .choose "fd" (.lit 129),   -- 712
    .choose "on" (.lit 2),   -- 713
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 714
    .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 793,   -- 715
    .assign "l" (.var "fdt"),   -- 716
    .assign "me" .cpu,   -- 717
    .load "self" (Ref.at "current" (.var "me")),   -- 718
    .br .tt 755,   -- 719
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 720
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 724,   -- 721
    .jmp 755,   -- 722
    .jmp 724,   -- 723
    .load "st" (Ref.at "state" (.var "old")),   -- 724
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 728,   -- 725
    .prim "pause",   -- 726
    .jmp 754,   -- 727
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 728
    .prim "preempt_disable",   -- 729
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 730
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 731
    .br (.ne (.var "sv") (.var "tk")) 736,   -- 732
    .prim "pause",   -- 733
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 734
    .jmp 732,   -- 735
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 736
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 737
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 743,   -- 738
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 739
    .prim "preempt_enable",   -- 740
    .jmp 755,   -- 741
    .jmp 754,   -- 742
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 743
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 744
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 745
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 746
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 747
    .load "st2" (Ref.at "state" (.var "self")),   -- 748
    .br (.eq (.var "st2") (.lit 0)) 753,   -- 749
    .prim "pause",   -- 750
    .load "st2" (Ref.at "state" (.var "self")),   -- 751
    .jmp 749,   -- 752
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 753
    .jmp 719,   -- 754
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 755
    .br (.ne (.var "f") (.sym "NULL" 0)) 760,   -- 756
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "on"),   -- 757
    .assign "r" (.lit 0),   -- 758
    .jmp 760,   -- 759
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 760
    .load "w" (Ref.at "waiters" (.var "l")),   -- 761
    .br (.eq (.var "w") (.lit 0)) 765,   -- 762
    .jmp 792,   -- 763
    .jmp 765,   -- 764
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 765
    .prim "preempt_disable",   -- 766
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 767
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 768
    .br (.ne (.var "sv") (.var "tk")) 773,   -- 769
    .prim "pause",   -- 770
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 771
    .jmp 769,   -- 772
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 773
    .br (.eq (.var "cnt") (.lit 0)) 777,   -- 774
    .assign "more" (.lit 0),   -- 775
    .jmp 787,   -- 776
    .choose "t" (.lit 5),   -- 777
    .load "m" (Ref.at "onts" (.var "t")),   -- 778
    .br (.ne (.var "m") (.var "l")) 783,   -- 779
    .choose "t" (.lit 5),   -- 780
    .load "m" (Ref.at "onts" (.var "t")),   -- 781
    .jmp 779,   -- 782
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 783
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 784
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 785
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 786
    .br (.eq (.var "more") (.lit 0)) 790,   -- 787
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 788
    .jmp 790,   -- 789
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 790
    .prim "preempt_enable",   -- 791
    .jmp 793,   -- 792
    .jmp 794,   -- 793
    .jmp 1306,   -- 794
    .br (.eq (.var "op") (.lit 11)) 1210,   -- 795
    .br (.ne (.var "tab") (.lit 0)) 1209,   -- 796
    .assign "fdt" (.var "tab"),   -- 797
    .assign "rb" (.sym "FD_MAX" 128),   -- 798
    .choose "minfd" (.lit 129),   -- 799
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 800
    .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 917,   -- 801
    .assign "l" (.var "fdt"),   -- 802
    .assign "me" .cpu,   -- 803
    .load "self" (Ref.at "current" (.var "me")),   -- 804
    .br .tt 841,   -- 805
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 806
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 810,   -- 807
    .jmp 841,   -- 808
    .jmp 810,   -- 809
    .load "st" (Ref.at "state" (.var "old")),   -- 810
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 814,   -- 811
    .prim "pause",   -- 812
    .jmp 840,   -- 813
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 814
    .prim "preempt_disable",   -- 815
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 816
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 817
    .br (.ne (.var "sv") (.var "tk")) 822,   -- 818
    .prim "pause",   -- 819
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 820
    .jmp 818,   -- 821
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 822
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 823
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 829,   -- 824
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 825
    .prim "preempt_enable",   -- 826
    .jmp 841,   -- 827
    .jmp 840,   -- 828
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 829
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 830
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 831
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 832
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 833
    .load "st2" (Ref.at "state" (.var "self")),   -- 834
    .br (.eq (.var "st2") (.lit 0)) 839,   -- 835
    .prim "pause",   -- 836
    .load "st2" (Ref.at "state" (.var "self")),   -- 837
    .jmp 835,   -- 838
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 839
    .jmp 805,   -- 840
    .assign "i" (.var "minfd"),   -- 841
    .br (.lt (.var "i") (.sym "FD_MAX" 128)) 884,   -- 842
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 843
    .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 844
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 882,   -- 845
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 846
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 847
    .load "w" (Ref.at "waiters" (.var "l")),   -- 848
    .br (.eq (.var "w") (.lit 0)) 852,   -- 849
    .jmp 879,   -- 850
    .jmp 852,   -- 851
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 852
    .prim "preempt_disable",   -- 853
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 854
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 855
    .br (.ne (.var "sv") (.var "tk")) 860,   -- 856
    .prim "pause",   -- 857
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 858
    .jmp 856,   -- 859
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 860
    .br (.eq (.var "cnt") (.lit 0)) 864,   -- 861
    .assign "more" (.lit 0),   -- 862
    .jmp 874,   -- 863
    .choose "t" (.lit 5),   -- 864
    .load "m" (Ref.at "onts" (.var "t")),   -- 865
    .br (.ne (.var "m") (.var "l")) 870,   -- 866
    .choose "t" (.lit 5),   -- 867
    .load "m" (Ref.at "onts" (.var "t")),   -- 868
    .jmp 866,   -- 869
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 870
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 871
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 872
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 873
    .br (.eq (.var "more") (.lit 0)) 877,   -- 874
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 875
    .jmp 877,   -- 876
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 877
    .prim "preempt_enable",   -- 878
    .assign "r" (.var "i"),   -- 879
    .jmp 918,   -- 880
    .jmp 882,   -- 881
    .assign "i" (.add (.var "i") (.lit 1)),   -- 882
    .jmp 842,   -- 883
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 884
    .load "w" (Ref.at "waiters" (.var "l")),   -- 885
    .br (.eq (.var "w") (.lit 0)) 889,   -- 886
    .jmp 916,   -- 887
    .jmp 889,   -- 888
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 889
    .prim "preempt_disable",   -- 890
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 891
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 892
    .br (.ne (.var "sv") (.var "tk")) 897,   -- 893
    .prim "pause",   -- 894
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 895
    .jmp 893,   -- 896
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 897
    .br (.eq (.var "cnt") (.lit 0)) 901,   -- 898
    .assign "more" (.lit 0),   -- 899
    .jmp 911,   -- 900
    .choose "t" (.lit 5),   -- 901
    .load "m" (Ref.at "onts" (.var "t")),   -- 902
    .br (.ne (.var "m") (.var "l")) 907,   -- 903
    .choose "t" (.lit 5),   -- 904
    .load "m" (Ref.at "onts" (.var "t")),   -- 905
    .jmp 903,   -- 906
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 907
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 908
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 909
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 910
    .br (.eq (.var "more") (.lit 0)) 914,   -- 911
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 912
    .jmp 914,   -- 913
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 914
    .prim "preempt_enable",   -- 915
    .jmp 918,   -- 916
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 917
    .assign "ra" (.var "r"),   -- 918
    .br (.lt (.var "ra") (.sym "FD_MAX" 128)) 1208,   -- 919
    .choose "two" (.lit 2),   -- 920
    .br (.ne (.var "two") (.lit 0)) 1043,   -- 921
    .choose "minfd" (.lit 129),   -- 922
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 923
    .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 1040,   -- 924
    .assign "l" (.var "fdt"),   -- 925
    .assign "me" .cpu,   -- 926
    .load "self" (Ref.at "current" (.var "me")),   -- 927
    .br .tt 964,   -- 928
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 929
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 933,   -- 930
    .jmp 964,   -- 931
    .jmp 933,   -- 932
    .load "st" (Ref.at "state" (.var "old")),   -- 933
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 937,   -- 934
    .prim "pause",   -- 935
    .jmp 963,   -- 936
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 937
    .prim "preempt_disable",   -- 938
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 939
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 940
    .br (.ne (.var "sv") (.var "tk")) 945,   -- 941
    .prim "pause",   -- 942
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 943
    .jmp 941,   -- 944
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 945
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 946
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 952,   -- 947
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 948
    .prim "preempt_enable",   -- 949
    .jmp 964,   -- 950
    .jmp 963,   -- 951
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 952
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 953
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 954
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 955
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 956
    .load "st2" (Ref.at "state" (.var "self")),   -- 957
    .br (.eq (.var "st2") (.lit 0)) 962,   -- 958
    .prim "pause",   -- 959
    .load "st2" (Ref.at "state" (.var "self")),   -- 960
    .jmp 958,   -- 961
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 962
    .jmp 928,   -- 963
    .assign "i" (.var "minfd"),   -- 964
    .br (.lt (.var "i") (.sym "FD_MAX" 128)) 1007,   -- 965
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 966
    .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 967
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1005,   -- 968
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 969
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 970
    .load "w" (Ref.at "waiters" (.var "l")),   -- 971
    .br (.eq (.var "w") (.lit 0)) 975,   -- 972
    .jmp 1002,   -- 973
    .jmp 975,   -- 974
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 975
    .prim "preempt_disable",   -- 976
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 977
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 978
    .br (.ne (.var "sv") (.var "tk")) 983,   -- 979
    .prim "pause",   -- 980
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 981
    .jmp 979,   -- 982
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 983
    .br (.eq (.var "cnt") (.lit 0)) 987,   -- 984
    .assign "more" (.lit 0),   -- 985
    .jmp 997,   -- 986
    .choose "t" (.lit 5),   -- 987
    .load "m" (Ref.at "onts" (.var "t")),   -- 988
    .br (.ne (.var "m") (.var "l")) 993,   -- 989
    .choose "t" (.lit 5),   -- 990
    .load "m" (Ref.at "onts" (.var "t")),   -- 991
    .jmp 989,   -- 992
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 993
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 994
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 995
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 996
    .br (.eq (.var "more") (.lit 0)) 1000,   -- 997
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 998
    .jmp 1000,   -- 999
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1000
    .prim "preempt_enable",   -- 1001
    .assign "r" (.var "i"),   -- 1002
    .jmp 1041,   -- 1003
    .jmp 1005,   -- 1004
    .assign "i" (.add (.var "i") (.lit 1)),   -- 1005
    .jmp 965,   -- 1006
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1007
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1008
    .br (.eq (.var "w") (.lit 0)) 1012,   -- 1009
    .jmp 1039,   -- 1010
    .jmp 1012,   -- 1011
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1012
    .prim "preempt_disable",   -- 1013
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1014
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1015
    .br (.ne (.var "sv") (.var "tk")) 1020,   -- 1016
    .prim "pause",   -- 1017
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1018
    .jmp 1016,   -- 1019
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1020
    .br (.eq (.var "cnt") (.lit 0)) 1024,   -- 1021
    .assign "more" (.lit 0),   -- 1022
    .jmp 1034,   -- 1023
    .choose "t" (.lit 5),   -- 1024
    .load "m" (Ref.at "onts" (.var "t")),   -- 1025
    .br (.ne (.var "m") (.var "l")) 1030,   -- 1026
    .choose "t" (.lit 5),   -- 1027
    .load "m" (Ref.at "onts" (.var "t")),   -- 1028
    .jmp 1026,   -- 1029
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1030
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1031
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1032
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1033
    .br (.eq (.var "more") (.lit 0)) 1037,   -- 1034
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1035
    .jmp 1037,   -- 1036
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1037
    .prim "preempt_enable",   -- 1038
    .jmp 1041,   -- 1039
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1040
    .assign "rb" (.var "r"),   -- 1041
    .jmp 1043,   -- 1042
    .br (.lt (.var "ra") (.sym "FD_MAX" 128)) 1207,   -- 1043
    .assign "fd" (.var "ra"),   -- 1044
    .assign "f" (.sym "NULL" 0),   -- 1045
    .choose "go" (.lit 2),   -- 1046
    .br (.ne (.var "go") (.lit 0)) 1055,   -- 1047
    .choose "nf" (.lit 3),   -- 1048
    .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1049
    .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1050
    .br (.eq (.var "ok") (.lit 0)) 1054,   -- 1051
    .assign "f" (.var "nf"),   -- 1052
    .jmp 1054,   -- 1053
    .jmp 1055,   -- 1054
    .br (.ne (.var "f") (.sym "NULL" 0)) 1132,   -- 1055
    .choose "cloexec" (.lit 2),   -- 1056
    .assign "l" (.var "fdt"),   -- 1057
    .assign "me" .cpu,   -- 1058
    .load "self" (Ref.at "current" (.var "me")),   -- 1059
    .br .tt 1096,   -- 1060
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1061
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1065,   -- 1062
    .jmp 1096,   -- 1063
    .jmp 1065,   -- 1064
    .load "st" (Ref.at "state" (.var "old")),   -- 1065
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1069,   -- 1066
    .prim "pause",   -- 1067
    .jmp 1095,   -- 1068
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1069
    .prim "preempt_disable",   -- 1070
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1071
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1072
    .br (.ne (.var "sv") (.var "tk")) 1077,   -- 1073
    .prim "pause",   -- 1074
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1075
    .jmp 1073,   -- 1076
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1077
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1078
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1084,   -- 1079
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1080
    .prim "preempt_enable",   -- 1081
    .jmp 1096,   -- 1082
    .jmp 1095,   -- 1083
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1084
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1085
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1086
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1087
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1088
    .load "st2" (Ref.at "state" (.var "self")),   -- 1089
    .br (.eq (.var "st2") (.lit 0)) 1094,   -- 1090
    .prim "pause",   -- 1091
    .load "st2" (Ref.at "state" (.var "self")),   -- 1092
    .jmp 1090,   -- 1093
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1094
    .jmp 1060,   -- 1095
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1096
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "f"),   -- 1097
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "cloexec"),   -- 1098
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1099
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1100
    .br (.eq (.var "w") (.lit 0)) 1104,   -- 1101
    .jmp 1131,   -- 1102
    .jmp 1104,   -- 1103
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1104
    .prim "preempt_disable",   -- 1105
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1106
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1107
    .br (.ne (.var "sv") (.var "tk")) 1112,   -- 1108
    .prim "pause",   -- 1109
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1110
    .jmp 1108,   -- 1111
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1112
    .br (.eq (.var "cnt") (.lit 0)) 1116,   -- 1113
    .assign "more" (.lit 0),   -- 1114
    .jmp 1126,   -- 1115
    .choose "t" (.lit 5),   -- 1116
    .load "m" (Ref.at "onts" (.var "t")),   -- 1117
    .br (.ne (.var "m") (.var "l")) 1122,   -- 1118
    .choose "t" (.lit 5),   -- 1119
    .load "m" (Ref.at "onts" (.var "t")),   -- 1120
    .jmp 1118,   -- 1121
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1122
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1123
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1124
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1125
    .br (.eq (.var "more") (.lit 0)) 1129,   -- 1126
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1127
    .jmp 1129,   -- 1128
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1129
    .prim "preempt_enable",   -- 1130
    .jmp 1204,   -- 1131
    .assign "l" (.var "fdt"),   -- 1132
    .assign "me" .cpu,   -- 1133
    .load "self" (Ref.at "current" (.var "me")),   -- 1134
    .br .tt 1171,   -- 1135
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1136
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1140,   -- 1137
    .jmp 1171,   -- 1138
    .jmp 1140,   -- 1139
    .load "st" (Ref.at "state" (.var "old")),   -- 1140
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1144,   -- 1141
    .prim "pause",   -- 1142
    .jmp 1170,   -- 1143
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1144
    .prim "preempt_disable",   -- 1145
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1146
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1147
    .br (.ne (.var "sv") (.var "tk")) 1152,   -- 1148
    .prim "pause",   -- 1149
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1150
    .jmp 1148,   -- 1151
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1152
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1153
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1159,   -- 1154
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1155
    .prim "preempt_enable",   -- 1156
    .jmp 1171,   -- 1157
    .jmp 1170,   -- 1158
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1159
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1160
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1161
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1162
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1163
    .load "st2" (Ref.at "state" (.var "self")),   -- 1164
    .br (.eq (.var "st2") (.lit 0)) 1169,   -- 1165
    .prim "pause",   -- 1166
    .load "st2" (Ref.at "state" (.var "self")),   -- 1167
    .jmp 1165,   -- 1168
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1169
    .jmp 1135,   -- 1170
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1171
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1172
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1173
    .br (.eq (.var "w") (.lit 0)) 1177,   -- 1174
    .jmp 1204,   -- 1175
    .jmp 1177,   -- 1176
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1177
    .prim "preempt_disable",   -- 1178
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1179
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1180
    .br (.ne (.var "sv") (.var "tk")) 1185,   -- 1181
    .prim "pause",   -- 1182
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1183
    .jmp 1181,   -- 1184
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1185
    .br (.eq (.var "cnt") (.lit 0)) 1189,   -- 1186
    .assign "more" (.lit 0),   -- 1187
    .jmp 1199,   -- 1188
    .choose "t" (.lit 5),   -- 1189
    .load "m" (Ref.at "onts" (.var "t")),   -- 1190
    .br (.ne (.var "m") (.var "l")) 1195,   -- 1191
    .choose "t" (.lit 5),   -- 1192
    .load "m" (Ref.at "onts" (.var "t")),   -- 1193
    .jmp 1191,   -- 1194
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1195
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1196
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1197
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1198
    .br (.eq (.var "more") (.lit 0)) 1202,   -- 1199
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1200
    .jmp 1202,   -- 1201
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1202
    .prim "preempt_enable",   -- 1203
    .assign "ra" (.var "rb"),   -- 1204
    .assign "rb" (.sym "FD_MAX" 128),   -- 1205
    .jmp 1043,   -- 1206
    .jmp 1208,   -- 1207
    .jmp 1209,   -- 1208
    .jmp 1306,   -- 1209
    .br (.ne (.var "tab") (.lit 0)) 1306,   -- 1210
    .assign "fdt" (.var "tab"),   -- 1211
    .assign "i" (.lit 0),   -- 1212
    .br (.lt (.var "i") (.sym "FD_MAX" 128)) 1305,   -- 1213
    .assign "l" (.var "fdt"),   -- 1214
    .assign "me" .cpu,   -- 1215
    .load "self" (Ref.at "current" (.var "me")),   -- 1216
    .br .tt 1253,   -- 1217
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1218
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1222,   -- 1219
    .jmp 1253,   -- 1220
    .jmp 1222,   -- 1221
    .load "st" (Ref.at "state" (.var "old")),   -- 1222
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1226,   -- 1223
    .prim "pause",   -- 1224
    .jmp 1252,   -- 1225
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1226
    .prim "preempt_disable",   -- 1227
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1228
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1229
    .br (.ne (.var "sv") (.var "tk")) 1234,   -- 1230
    .prim "pause",   -- 1231
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1232
    .jmp 1230,   -- 1233
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1234
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1235
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1241,   -- 1236
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1237
    .prim "preempt_enable",   -- 1238
    .jmp 1253,   -- 1239
    .jmp 1252,   -- 1240
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1241
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1242
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1243
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1244
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1245
    .load "st2" (Ref.at "state" (.var "self")),   -- 1246
    .br (.eq (.var "st2") (.lit 0)) 1251,   -- 1247
    .prim "pause",   -- 1248
    .load "st2" (Ref.at "state" (.var "self")),   -- 1249
    .jmp 1247,   -- 1250
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1251
    .jmp 1217,   -- 1252
    .assign "f" (.sym "NULL" 0),   -- 1253
    .br (.and (.lt (.var "i") (.sym "FD_MAX" 128)) (.eq (.var "f") (.sym "NULL" 0))) 1264,   -- 1254
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1255
    .load "e" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1256
    .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 1262,   -- 1257
    .assign "f" (.var "s"),   -- 1258
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 1259
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 1260
    .jmp 1262,   -- 1261
    .assign "i" (.add (.var "i") (.lit 1)),   -- 1262
    .jmp 1254,   -- 1263
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1264
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1265
    .br (.eq (.var "w") (.lit 0)) 1269,   -- 1266
    .jmp 1296,   -- 1267
    .jmp 1269,   -- 1268
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1269
    .prim "preempt_disable",   -- 1270
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1271
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1272
    .br (.ne (.var "sv") (.var "tk")) 1277,   -- 1273
    .prim "pause",   -- 1274
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1275
    .jmp 1273,   -- 1276
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1277
    .br (.eq (.var "cnt") (.lit 0)) 1281,   -- 1278
    .assign "more" (.lit 0),   -- 1279
    .jmp 1291,   -- 1280
    .choose "t" (.lit 5),   -- 1281
    .load "m" (Ref.at "onts" (.var "t")),   -- 1282
    .br (.ne (.var "m") (.var "l")) 1287,   -- 1283
    .choose "t" (.lit 5),   -- 1284
    .load "m" (Ref.at "onts" (.var "t")),   -- 1285
    .jmp 1283,   -- 1286
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1287
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1288
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1289
    .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1290
    .br (.eq (.var "more") (.lit 0)) 1294,   -- 1291
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1292
    .jmp 1294,   -- 1293
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1294
    .prim "preempt_enable",   -- 1295
    .br (.ne (.var "f") (.sym "NULL" 0)) 1304,   -- 1296
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1297
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1298
    .br (.ne (.var "sn") (.var "ov")) 1303,   -- 1299
    .assign "ov" (.var "sn"),   -- 1300
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1301
    .jmp 1299,   -- 1302
    .jmp 1304,   -- 1303
    .jmp 1213,   -- 1304
    .jmp 1306,   -- 1305
    .br (.ne (.var "pt") (.lit 0)) 1335,   -- 1306
    .assign "fdt" (.var "pt"),   -- 1307
    .load "ov" (Ref.at "refs" (.var "fdt")),   -- 1308
    .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1309
    .br (.ne (.var "sn") (.var "ov")) 1314,   -- 1310
    .assign "ov" (.var "sn"),   -- 1311
    .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1312
    .jmp 1310,   -- 1313
    .br (.ne (.var "ov") (.lit 1)) 1317,   -- 1314
    .jmp 1333,   -- 1315
    .jmp 1317,   -- 1316
    .assign "i" (.lit 0),   -- 1317
    .br (.lt (.var "i") (.sym "FD_MAX" 128)) 1332,   -- 1318
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1319
    .br (.ne (.var "f") (.sym "NULL" 0)) 1329,   -- 1320
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 1321
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1322
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1323
    .br (.ne (.var "sn") (.var "ov")) 1328,   -- 1324
    .assign "ov" (.var "sn"),   -- 1325
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1326
    .jmp 1324,   -- 1327
    .jmp 1329,   -- 1328
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 1329
    .assign "i" (.add (.var "i") (.lit 1)),   -- 1330
    .jmp 1318,   -- 1331
    .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 1332
    .assign "pt" (.lit 0),   -- 1333
    .jmp 1335,   -- 1334
    .br (.ne (.var "pf") (.lit 0)) 1345,   -- 1335
    .assign "f" (.var "pf"),   -- 1336
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1337
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1338
    .br (.ne (.var "sn") (.var "ov")) 1343,   -- 1339
    .assign "ov" (.var "sn"),   -- 1340
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1341
    .jmp 1339,   -- 1342
    .assign "pf" (.lit 0),   -- 1343
    .jmp 1345,   -- 1344
    .jmp 2   -- 1345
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
theorem sim_chunk8 : (List.range' 800 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk9 : (List.range' 900 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk10 : (List.range' 1000 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk11 : (List.range' 1100 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk12 : (List.range' 1200 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk13 : (List.range' 1300 46).all simAt = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by
  rw [progC_eq, progA_eq]
  unfold simOK
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 1346 := by
    have := List.mem_range.1 hp
    have e : progCL.length = 1346 := by decide +kernel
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
  by_cases h8 : p < 900
  · exact List.all_eq_true.1 sim_chunk8 p (hmem 800 100 (by omega) (by omega))
  by_cases h9 : p < 1000
  · exact List.all_eq_true.1 sim_chunk9 p (hmem 900 100 (by omega) (by omega))
  by_cases h10 : p < 1100
  · exact List.all_eq_true.1 sim_chunk10 p (hmem 1000 100 (by omega) (by omega))
  by_cases h11 : p < 1200
  · exact List.all_eq_true.1 sim_chunk11 p (hmem 1100 100 (by omega) (by omega))
  by_cases h12 : p < 1300
  · exact List.all_eq_true.1 sim_chunk12 p (hmem 1200 100 (by omega) (by omega))
  · exact List.all_eq_true.1 sim_chunk13 p (hmem 1300 46 (by omega) (by omega))

/-! ## The theorems, read off the concrete program

A concrete CPU is read through the pc map (`rmap.abs`): its role, and so
the references it holds, are those of the abstract pc it stands at. -/

/-- The roles read kept locals only, so the projection does not move
them: by computation (a `simp` would rewrite the conditions and not
their instances). -/
theorem heldF_proj (c : Cpu) : heldF (rmap.proj c) = heldF c := rfl
theorem heldT_proj (c : Cpu) : heldT (rmap.proj c) = heldT c := rfl
theorem heldR_proj (c : Cpu) : heldR (rmap.proj c) = heldR c := rfl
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
    (hp : (rmap.abs (s.cpu c)).pc = 44 ∨ (rmap.abs (s.cpu c)).pc = 141 ∨ (rmap.abs (s.cpu c)).pc = 209)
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

/-! ### Reserved slots

A slot is reserved by fd_reserve (taken, naming no file), and stays
so until fd_commit puts a file in it or fd_unreserve gives it back.
The mark is the word `resv` beside the slot's own; what follows is
what the mark means, in every state the C reaches. -/

/-- A reserved slot holds no reference: its slot word is empty, so
`open_file_count` counts no file for it. -/
theorem reserved_empty {s : Sys n} (h : Reach progC (init n) s) (a : Nat) (hr : s.g "resv" a ≠ 0) :
    s.g "slot" a = 0 := by
  obtain ⟨s', hi, hw, -⟩ := refines h
  rw [hw "resv" a rfl] at hr
  rw [hw "slot" a rfl]
  exact hi.rempty a hr

/-- A slot's mark is the number of CPUs holding it reserved, and is
at most one. -/
theorem reserved_count {s : Sys n} (h : Reach progC (init n) s) (a : Nat) :
    s.g "resv" a = cpuSum s.cpu (fun c => (heldR (rmap.abs c)).count a) ∧ s.g "resv" a ≤ 1 := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hw "resv" a rfl]
  refine ⟨?_, hi.rone a⟩
  rw [hi.rcount a]
  exact (cpuSum_congr (fun c => by simp only [hc c, heldR_proj])).symm

/-- A reserved slot is one CPU's until it is committed or given back:
no other CPU holds it, and a CPU holds it once. -/
theorem reserved_alone {s : Sys n} (h : Reach progC (init n) s) (a : Nat) {c c' : Fin n} (hne : c ≠ c')
    (hc : a ∈ heldR (rmap.abs (s.cpu c))) :
    a ∉ heldR (rmap.abs (s.cpu c')) ∧ (heldR (rmap.abs (s.cpu c))).count a = 1 ∧ s.g "resv" a = 1 := by
  obtain ⟨e, h1⟩ := reserved_count h a
  have h2 := cpuSum_ge2 s.cpu (fun c => (heldR (rmap.abs c)).count a) hne
  have h3 := count_pos_of_mem hc
  refine ⟨fun hc' => ?_, by omega, by omega⟩
  have := count_pos_of_mem hc'
  omega

/-- A reserved slot is not handed out again: fd_install's store of a
file, fd_dup2's, and each fd_reserve's store of the mark are to a
slot whose mark is clear (read under the table's lock, which the CPU
still holds). -/
theorem handout_unreserved {s : Sys n} (h : Reach progC (init n) s) (c : Fin n) :
    (((rmap.abs (s.cpu c)).pc = 107 ∨ (rmap.abs (s.cpu c)).pc = 296 ∨ (rmap.abs (s.cpu c)).pc = 327) →
      s.g "resv" ((s.cpu c).l "fdt" * 128 + (s.cpu c).l "i") = 0) ∧
    ((rmap.abs (s.cpu c)).pc = 210 →
      s.g "resv" ((s.cpu c).l "fdt" * 128 + (s.cpu c).l "newfd") = 0) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  have hg := hi.glob c
  have e1 : (s.cpu c).l "fdt" = (s'.cpu c).l "fdt" := refines_local' hc c "fdt" rfl
  have e2 : (s.cpu c).l "i" = (s'.cpu c).l "i" := refines_local' hc c "i" rfl
  have e3 : (s.cpu c).l "newfd" = (s'.cpu c).l "newfd" := refines_local' hc c "newfd" rfl
  rw [hc c]
  simp only [RMap.proj]
  rw [e1, e2, e3, hw "resv" _ rfl, hw "resv" _ rfl]
  refine ⟨fun hp => ?_, fun hp => hg.dpRZ (by omega)⟩
  rcases hp with hp | hp | hp
  · exact hg.inRZ hp
  · exact hg.r1RZ hp
  · exact hg.r2RZ hp

/-- A reserved slot is not seen by a get: fd_lookup's load of it
reads no file, so nothing is got. -/
theorem reserved_unseen {s : Sys n} (h : Reach progC (init n) s) (c : Fin n)
    (hp : (rmap.abs (s.cpu c)).pc = 140 ∨ (rmap.abs (s.cpu c)).pc = 141)
    (hr : s.g "resv" ((s.cpu c).l "fdt" * 128 + (s.cpu c).l "fd") ≠ 0) : (s.cpu c).l "f" = 0 := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  have e1 : (s.cpu c).l "fdt" = (s'.cpu c).l "fdt" := refines_local' hc c "fdt" rfl
  have e2 : (s.cpu c).l "fd" = (s'.cpu c).l "fd" := refines_local' hc c "fd" rfl
  have e3 : (s.cpu c).l "f" = (s'.cpu c).l "f" := refines_local' hc c "f" rfl
  rw [hc c] at hp
  simp only [RMap.proj] at hp
  rw [e1, e2, hw "resv" _ rfl] at hr
  rw [e3, ← (hi.glob c).luF (by omega)]
  exact hi.rempty _ hr

/-- info: 'Files.Fd.reserved_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reserved_empty
/-- info: 'Files.Fd.reserved_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reserved_count
/-- info: 'Files.Fd.reserved_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reserved_alone
/-- info: 'Files.Fd.handout_unreserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handout_unreserved
/-- info: 'Files.Fd.reserved_unseen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reserved_unseen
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
