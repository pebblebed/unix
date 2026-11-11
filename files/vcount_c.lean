-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vcount_inv

/-!
# files/vcount_c.lean

The joined count of files/vcount.lean, of the program as the C has
it: the adaptive lock's real bodies where vcount.lean has its
specification, and vnode.c's own `vnode_put` (the decrement, then the
filesystem's release where the exchange took the count from one to
zero) where fscontext.lean's model of that call has the decrement
alone. model/Refine.lean carries the invariant: every state this
program reaches projects, through the pc map, to a state vcount.lean's
program reaches (`refines`); the check is `sim_ok`, by `decide` in
chunks, as files/fscontext_inv.lean's.

`relink` is the one change to fscontext.lean's statements: the body
inlined at each call whose text is `vnode_put(f)` is
files/vnode.lean's `vnodePutS`, the statement vnode.c's `vnode_put` is
printed from. The call texts are untouched, so fscontext.c is the
printer's output of either. `vnode_get`'s body is the same statement
in the two modules already (`get_same`). So this program inlines, at
every call, the body the C calls. One body is inlined up to the names
of two locals: adaptive_release's `w` and `m`, which vnode.lean also
uses (`rnS`); a C function's locals are its own, the model's are the
CPU's, and files/fscontext_inv.lean could inline the release as it
stands only because fscontext.lean has no local of either name.

The theorems are vcount_inv.lean's, of every state this program
reaches, for any number of CPUs: `vnode_count_c`, `freed_unnamed_c`,
`named_live_c`, `held_live_c`. A CPU is read through the pc map
(`rmap.abs`): what it holds is what vcount.lean's program holds at
the pc it stands for. The filesystem's release is in the text of
vnode.c's `vnode_put`, under the test that the exchange replaced a
one, wherever it is called from (fscontext's four calls now among
them); `freed_unnamed_c` is what holds then, and as long as the count
stays zero. Whether it stays zero until the release has run is the
filesystem's (a lookup may hand a vnode out again whatever its count,
files/INVARIANTS.md, vnode_ops), not the core's.
-/

set_option warningAsError true

namespace Files.Vc
open Model Files.Join Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

/-! ## The program as the C has it -/

/-- The statement with vnode.c's `vnode_put` inlined at fscontext's
calls of it. -/
def relink : Stmt → Stmt
  | .seq a b => .seq (relink a) (relink b)
  | .ite c t e => .ite c (relink t) (relink e)
  | .«while» c b => .«while» c (relink b)
  | .call txt b => if txt = "vnode_put(f)" then .call txt (Vn.vnodePutS "f") else .call txt (relink b)
  | .ghost b => .ghost (relink b)
  | .block b => .block (relink b)
  | s => s

/-- fscontext.lean's model of `vnode_get` is vnode.lean's statement. -/
theorem get_same (x : String) : Fsc.vnodeGet x = .call s!"vnode_get({x})" (Vn.vnodeGetS x) := rfl

/-- The lock's release with its two private locals `w` and `m`
renamed: vnode.lean has locals of those names (a walk's result, a
mount), the C's are each function's own, and the model has one
namespace for a CPU. -/
def rn (x : String) : String := if x = "w" then "lw" else if x = "m" then "lm" else x
def rnE : Expr → Expr
  | .var x => .var (rn x)
  | .add a b => .add (rnE a) (rnE b)
  | .mul a b => .mul (rnE a) (rnE b)
  | .mod a b => .mod (rnE a) (rnE b)
  | .sub a b => .sub (rnE a) (rnE b)
  | e => e
def rnR (r : Ref) : Ref := { r with idx := r.idx.map rnE }
def rnC : Cond → Cond
  | .eq a b => .eq (rnE a) (rnE b)
  | .ne a b => .ne (rnE a) (rnE b)
  | .lt a b => .lt (rnE a) (rnE b)
  | .and a b => .and (rnC a) (rnC b)
  | .or a b => .or (rnC a) (rnC b)
  | .tt => .tt
def rnS : Stmt → Stmt
  | .seq a b => .seq (rnS a) (rnS b)
  | .assign x e => .assign (rn x) (rnE e)
  | .load x r => .load (rn x) (rnR r)
  | .store r e => .store (rnR r) (rnE e)
  | .fetchAdd x r e => .fetchAdd (rn x) (rnR r) (rnE e)
  | .cas x r a b => .cas (rn x) (rnR r) (rnE a) (rnE b)
  | .xchg x r e => .xchg (rn x) (rnR r) (rnE e)
  | .choose x b => .choose (rn x) (rnE b)
  | .ite c t e => .ite (rnC c) (rnS t) (rnS e)
  | .«while» c b => .«while» (rnC c) (rnS b)
  | .call t b => .call t (rnS b)
  | .ghost b => .ghost (rnS b)
  | .block b => .block (rnS b)
  | s => s

/-- vcount.lean's test over the real bodies. -/
def testC : Stmt :=
  .seq initCpu
  (.«while» .tt (.seq (.assign "f" (.lit 0)) (.seq (.choose "side" (.lit 2))
     (.ite (.eq (.var "side") (.lit 0)) (bodyOf Vn.test)
       (relink (bodyOf (Fsc.test acquire (rnS release))))))))

def progC : List Instr := compile testC 0

/-- The pc map, computed from the two statements walked together: an
acquire's or a release's real body maps by the specification's
tables, a relinked `vnode_put`'s release test to the pc after the
decrement, everything else one to one. -/
def phiOf : Stmt → Stmt → Nat → List Nat
  | .seq a b, .seq a' b', p => phiOf a a' p ++ phiOf b b' (p + a'.size)
  | .ite _ t e, .ite _ t' e', p =>
      [p] ++ phiOf t t' (p + 1) ++ [p + 1 + t'.size] ++ phiOf e e' (p + 1 + t'.size + 1)
  | .«while» _ b, .«while» _ b', p => [p] ++ phiOf b b' (p + 1) ++ [p + 1 + b'.size]
  | .call txt b, .call _ b', p =>
      if txt.startsWith "adaptive_acquire" then acquireMap.map (· + p)
      else if txt.startsWith "adaptive_release" then releaseMap.map (· + p)
      else if txt = "vnode_put(f)" then
        (List.range b'.size).map (· + p) ++ List.replicate (b.size - b'.size) (p + b'.size)
      else phiOf b b' p
  | .ghost b, .ghost b', p => phiOf b b' p
  | .block b, .block b', p => phiOf b b' p
  | s, _, p => (List.range s.size).map (· + p)

/-- The pc map as a literal (the `#guard` keeps it with `phiOf`). -/
def phiTable : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73,
   74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97,
   98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116,
   117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135,
   136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154,
   155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173,
   174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192,
   193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211,
   212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230,
   231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249,
   250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268,
   269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287,
   288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306,
   307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325,
   326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344,
   345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363,
   364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382,
   383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401,
   402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420,
   421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439,
   440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 453, 453, 453, 453, 453, 453, 448,
   449, 449, 449, 449, 449, 449, 449, 449, 450, 451, 451, 451, 453, 453, 453, 453, 453, 453, 453,
   453, 453, 453, 453, 453, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 463, 463, 463,
   463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463,
   463, 463, 463, 463, 463, 463, 463, 463, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473,
   474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492,
   493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511,
   513, 513, 513, 513, 513, 513, 508, 509, 509, 509, 509, 509, 509, 509, 509, 510, 511, 511, 511,
   513, 513, 513, 513, 513, 513, 513, 513, 513, 513, 513, 513, 513, 514, 515, 516, 517, 517, 517,
   517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517,
   517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526,
   527, 528, 529, 531, 531, 531, 531, 531, 531, 526, 527, 527, 527, 527, 527, 527, 527, 527, 528,
   529, 529, 529, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 532, 533, 534,
   535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535,
   535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 536, 537, 538, 539, 540, 541,
   542, 543, 544, 545, 546, 547, 548, 550, 550, 550, 550, 550, 550, 545, 546, 546, 546, 546, 546,
   546, 546, 546, 547, 548, 548, 548, 550, 550, 550, 550, 550, 550, 550, 550, 550, 550, 550, 550,
   550, 551, 552, 553, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554,
   554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 555, 556,
   557, 558, 559, 560, 560, 560, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572,
   573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 586, 586, 586, 587, 588,
   589, 590, 591, 592, 593, 594, 594, 594, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604,
   605, 605, 605, 605, 606, 607]

#guard phiOf testC (test absAcquire absRelease) 0 == phiTable

/-- The words and locals vcount.lean's program has: the two modules',
and the lock's interface. -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "slot" || w == "umask" || w == "refs" ||
                      w == "vcnt" || w == "clive" || w == "box" || w == "ext" || w == "fext" ||
                      w == "fv" || w == "frefs" || w == "flive" || w == "mroot" || w == "mcov" ||
                      w == "mlive"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" || x == "tab" ||
                      x == "nt" || x == "ok" || x == "src" || x == "f" || x == "e" || x == "bx" ||
                      x == "pt" || x == "fc" || x == "root" || x == "hv" || x == "mv" || x == "nv" ||
                      x == "pv" || x == "ov" || x == "sn" || x == "side" || x == "v" || x == "nf" ||
                      x == "r" || x == "x" || x == "mf" || x == "hf" || x == "at" || x == "nm" ||
                      x == "m" || x == "start" || x == "cur" || x == "wk" || x == "w" || x == "dir" ||
                      x == "sk" || x == "c" || x == "nd"
    φ := fun p => phiTable.getD p 608 }

set_option maxRecDepth 16000 in
/-- The program as a literal, so the check reads it rather than
compiling it at every instruction. -/
def progCL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 864,   -- 2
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
      .jmp 863,   -- 407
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
      .jmp 814,   -- 430
      .br (.eq (.var "op") (.lit 1)) 532,   -- 431
      .br (.ne (.var "tab") (.lit 0)) 531,   -- 432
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
      .jmp 524,   -- 443
      .jmp 445,   -- 444
      .assign "l" (.var "src"),   -- 445
      .assign "me" .cpu,   -- 446
      .load "self" (Ref.at "current" (.var "me")),   -- 447
      .br .tt 484,   -- 448
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 449
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 453,   -- 450
      .jmp 484,   -- 451
      .jmp 453,   -- 452
      .load "st" (Ref.at "state" (.var "old")),   -- 453
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 457,   -- 454
      .prim "pause",   -- 455
      .jmp 483,   -- 456
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 457
      .prim "preempt_disable",   -- 458
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 459
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 460
      .br (.ne (.var "sv") (.var "tk")) 465,   -- 461
      .prim "pause",   -- 462
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 463
      .jmp 461,   -- 464
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 465
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 466
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 472,   -- 467
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 468
      .prim "preempt_enable",   -- 469
      .jmp 484,   -- 470
      .jmp 483,   -- 471
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 472
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 473
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 474
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 475
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 476
      .load "st2" (Ref.at "state" (.var "self")),   -- 477
      .br (.eq (.var "st2") (.lit 0)) 482,   -- 478
      .prim "pause",   -- 479
      .load "st2" (Ref.at "state" (.var "self")),   -- 480
      .jmp 478,   -- 481
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 482
      .jmp 448,   -- 483
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 0))),   -- 484
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 485
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "f"),   -- 486
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 1))),   -- 487
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 488
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "f"),   -- 489
      .load "e" (Ref.at "umask" (.var "src")),   -- 490
      .store (Ref.at "umask" (.var "nt")) (.var "e"),   -- 491
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 492
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 493
      .br (.eq (.var "lw") (.lit 0)) 497,   -- 494
      .jmp 524,   -- 495
      .jmp 497,   -- 496
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 497
      .prim "preempt_disable",   -- 498
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 499
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 500
      .br (.ne (.var "sv") (.var "tk")) 505,   -- 501
      .prim "pause",   -- 502
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 503
      .jmp 501,   -- 504
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 505
      .br (.eq (.var "cnt") (.lit 0)) 509,   -- 506
      .assign "more" (.lit 0),   -- 507
      .jmp 519,   -- 508
      .choose "t" (.lit 5),   -- 509
      .load "lm" (Ref.at "onts" (.var "t")),   -- 510
      .br (.ne (.var "lm") (.var "l")) 515,   -- 511
      .choose "t" (.lit 5),   -- 512
      .load "lm" (Ref.at "onts" (.var "t")),   -- 513
      .jmp 511,   -- 514
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 515
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 516
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 517
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 518
      .br (.eq (.var "more") (.lit 0)) 522,   -- 519
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 520
      .jmp 522,   -- 521
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 522
      .prim "preempt_enable",   -- 523
      .br (.ne (.var "nt") (.lit 0)) 530,   -- 524
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 525
      .br (.ne (.var "bx") (.lit 0)) 529,   -- 526
      .assign "pt" (.var "nt"),   -- 527
      .jmp 529,   -- 528
      .jmp 530,   -- 529
      .jmp 531,   -- 530
      .jmp 814,   -- 531
      .br (.eq (.var "op") (.lit 2)) 542,   -- 532
      .br (.ne (.var "tab") (.lit 0)) 541,   -- 533
      .assign "fc" (.var "tab"),   -- 534
      .fetchAdd "_" (Ref.at "refs" (.var "fc")) (.lit 1),   -- 535
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 536
      .br (.ne (.var "bx") (.lit 0)) 540,   -- 537
      .assign "pt" (.var "tab"),   -- 538
      .jmp 540,   -- 539
      .jmp 541,   -- 540
      .jmp 814,   -- 541
      .br (.eq (.var "op") (.lit 3)) 547,   -- 542
      .br (.eq (.var "tab") (.lit 0)) 546,   -- 543
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 544
      .jmp 546,   -- 545
      .jmp 814,   -- 546
      .br (.eq (.var "op") (.lit 4)) 553,   -- 547
      .br (.ne (.var "tab") (.lit 0)) 552,   -- 548
      .assign "pt" (.var "tab"),   -- 549
      .assign "tab" (.lit 0),   -- 550
      .jmp 552,   -- 551
      .jmp 814,   -- 552
      .br (.eq (.var "op") (.lit 5)) 563,   -- 553
      .br (.eq (.var "hv") (.lit 0)) 562,   -- 554
      .choose "mv" (.lit 3),   -- 555
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 556
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 557
      .br (.eq (.var "ok") (.lit 0)) 561,   -- 558
      .assign "hv" (.var "mv"),   -- 559
      .jmp 561,   -- 560
      .jmp 562,   -- 561
      .jmp 814,   -- 562
      .br (.eq (.var "op") (.lit 6)) 642,   -- 563
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 641,   -- 564
      .assign "fc" (.var "tab"),   -- 565
      .assign "l" (.var "fc"),   -- 566
      .assign "me" .cpu,   -- 567
      .load "self" (Ref.at "current" (.var "me")),   -- 568
      .br .tt 605,   -- 569
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 570
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 574,   -- 571
      .jmp 605,   -- 572
      .jmp 574,   -- 573
      .load "st" (Ref.at "state" (.var "old")),   -- 574
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 578,   -- 575
      .prim "pause",   -- 576
      .jmp 604,   -- 577
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 578
      .prim "preempt_disable",   -- 579
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 580
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 581
      .br (.ne (.var "sv") (.var "tk")) 586,   -- 582
      .prim "pause",   -- 583
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 584
      .jmp 582,   -- 585
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 586
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 587
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 593,   -- 588
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 589
      .prim "preempt_enable",   -- 590
      .jmp 605,   -- 591
      .jmp 604,   -- 592
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 593
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 594
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 595
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 596
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 597
      .load "st2" (Ref.at "state" (.var "self")),   -- 598
      .br (.eq (.var "st2") (.lit 0)) 603,   -- 599
      .prim "pause",   -- 600
      .load "st2" (Ref.at "state" (.var "self")),   -- 601
      .jmp 599,   -- 602
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 603
      .jmp 569,   -- 604
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 605
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 606
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 607
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 608
      .br (.eq (.var "lw") (.lit 0)) 612,   -- 609
      .jmp 639,   -- 610
      .jmp 612,   -- 611
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 612
      .prim "preempt_disable",   -- 613
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 614
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 615
      .br (.ne (.var "sv") (.var "tk")) 620,   -- 616
      .prim "pause",   -- 617
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 618
      .jmp 616,   -- 619
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 620
      .br (.eq (.var "cnt") (.lit 0)) 624,   -- 621
      .assign "more" (.lit 0),   -- 622
      .jmp 634,   -- 623
      .choose "t" (.lit 5),   -- 624
      .load "lm" (Ref.at "onts" (.var "t")),   -- 625
      .br (.ne (.var "lm") (.var "l")) 630,   -- 626
      .choose "t" (.lit 5),   -- 627
      .load "lm" (Ref.at "onts" (.var "t")),   -- 628
      .jmp 626,   -- 629
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 630
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 631
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 632
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 633
      .br (.eq (.var "more") (.lit 0)) 637,   -- 634
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 635
      .jmp 637,   -- 636
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 637
      .prim "preempt_enable",   -- 638
      .assign "hv" (.var "f"),   -- 639
      .jmp 641,   -- 640
      .jmp 814,   -- 641
      .br (.eq (.var "op") (.lit 7)) 721,   -- 642
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 720,   -- 643
      .assign "fc" (.var "tab"),   -- 644
      .assign "l" (.var "fc"),   -- 645
      .assign "me" .cpu,   -- 646
      .load "self" (Ref.at "current" (.var "me")),   -- 647
      .br .tt 684,   -- 648
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 649
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 653,   -- 650
      .jmp 684,   -- 651
      .jmp 653,   -- 652
      .load "st" (Ref.at "state" (.var "old")),   -- 653
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 657,   -- 654
      .prim "pause",   -- 655
      .jmp 683,   -- 656
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 657
      .prim "preempt_disable",   -- 658
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 659
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 660
      .br (.ne (.var "sv") (.var "tk")) 665,   -- 661
      .prim "pause",   -- 662
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 663
      .jmp 661,   -- 664
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 665
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 666
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 672,   -- 667
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 668
      .prim "preempt_enable",   -- 669
      .jmp 684,   -- 670
      .jmp 683,   -- 671
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 672
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 673
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 674
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 675
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 676
      .load "st2" (Ref.at "state" (.var "self")),   -- 677
      .br (.eq (.var "st2") (.lit 0)) 682,   -- 678
      .prim "pause",   -- 679
      .load "st2" (Ref.at "state" (.var "self")),   -- 680
      .jmp 678,   -- 681
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 682
      .jmp 648,   -- 683
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 684
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 685
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 686
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 687
      .br (.eq (.var "lw") (.lit 0)) 691,   -- 688
      .jmp 718,   -- 689
      .jmp 691,   -- 690
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 691
      .prim "preempt_disable",   -- 692
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 693
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 694
      .br (.ne (.var "sv") (.var "tk")) 699,   -- 695
      .prim "pause",   -- 696
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 697
      .jmp 695,   -- 698
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 699
      .br (.eq (.var "cnt") (.lit 0)) 703,   -- 700
      .assign "more" (.lit 0),   -- 701
      .jmp 713,   -- 702
      .choose "t" (.lit 5),   -- 703
      .load "lm" (Ref.at "onts" (.var "t")),   -- 704
      .br (.ne (.var "lm") (.var "l")) 709,   -- 705
      .choose "t" (.lit 5),   -- 706
      .load "lm" (Ref.at "onts" (.var "t")),   -- 707
      .jmp 705,   -- 708
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 709
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 710
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 711
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 712
      .br (.eq (.var "more") (.lit 0)) 716,   -- 713
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 714
      .jmp 716,   -- 715
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 716
      .prim "preempt_enable",   -- 717
      .assign "hv" (.var "f"),   -- 718
      .jmp 720,   -- 719
      .jmp 814,   -- 720
      .br (.eq (.var "op") (.lit 8)) 810,   -- 721
      .br (.and (.ne (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 809,   -- 722
      .assign "fc" (.var "tab"),   -- 723
      .assign "nv" (.var "hv"),   -- 724
      .assign "l" (.var "fc"),   -- 725
      .assign "me" .cpu,   -- 726
      .load "self" (Ref.at "current" (.var "me")),   -- 727
      .br .tt 764,   -- 728
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 729
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 733,   -- 730
      .jmp 764,   -- 731
      .jmp 733,   -- 732
      .load "st" (Ref.at "state" (.var "old")),   -- 733
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 737,   -- 734
      .prim "pause",   -- 735
      .jmp 763,   -- 736
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 737
      .prim "preempt_disable",   -- 738
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 739
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 740
      .br (.ne (.var "sv") (.var "tk")) 745,   -- 741
      .prim "pause",   -- 742
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 743
      .jmp 741,   -- 744
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 745
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 746
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 752,   -- 747
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 748
      .prim "preempt_enable",   -- 749
      .jmp 764,   -- 750
      .jmp 763,   -- 751
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 752
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 753
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 754
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 755
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 756
      .load "st2" (Ref.at "state" (.var "self")),   -- 757
      .br (.eq (.var "st2") (.lit 0)) 762,   -- 758
      .prim "pause",   -- 759
      .load "st2" (Ref.at "state" (.var "self")),   -- 760
      .jmp 758,   -- 761
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 762
      .jmp 728,   -- 763
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 764
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.var "nv"),   -- 765
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 766
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 767
      .br (.eq (.var "lw") (.lit 0)) 771,   -- 768
      .jmp 798,   -- 769
      .jmp 771,   -- 770
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 771
      .prim "preempt_disable",   -- 772
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 773
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 774
      .br (.ne (.var "sv") (.var "tk")) 779,   -- 775
      .prim "pause",   -- 776
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 777
      .jmp 775,   -- 778
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 779
      .br (.eq (.var "cnt") (.lit 0)) 783,   -- 780
      .assign "more" (.lit 0),   -- 781
      .jmp 793,   -- 782
      .choose "t" (.lit 5),   -- 783
      .load "lm" (Ref.at "onts" (.var "t")),   -- 784
      .br (.ne (.var "lm") (.var "l")) 789,   -- 785
      .choose "t" (.lit 5),   -- 786
      .load "lm" (Ref.at "onts" (.var "t")),   -- 787
      .jmp 785,   -- 788
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 789
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 790
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 791
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 792
      .br (.eq (.var "more") (.lit 0)) 796,   -- 793
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 794
      .jmp 796,   -- 795
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 796
      .prim "preempt_enable",   -- 797
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 798
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 799
      .br (.ne (.var "sn") (.var "ov")) 804,   -- 800
      .assign "ov" (.var "sn"),   -- 801
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 802
      .jmp 800,   -- 803
      .br (.eq (.var "ov") (.lit 1)) 807,   -- 804
      .prim "vnode_release(f)",   -- 805
      .jmp 807,   -- 806
      .assign "hv" (.lit 0),   -- 807
      .jmp 809,   -- 808
      .jmp 814,   -- 809
      .br (.ne (.var "hv") (.lit 0)) 814,   -- 810
      .assign "pv" (.var "hv"),   -- 811
      .assign "hv" (.lit 0),   -- 812
      .jmp 814,   -- 813
      .br (.ne (.var "pt") (.lit 0)) 850,   -- 814
      .assign "fc" (.var "pt"),   -- 815
      .load "ov" (Ref.at "refs" (.var "fc")),   -- 816
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 817
      .br (.ne (.var "sn") (.var "ov")) 822,   -- 818
      .assign "ov" (.var "sn"),   -- 819
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 820
      .jmp 818,   -- 821
      .br (.ne (.var "ov") (.lit 1)) 825,   -- 822
      .jmp 848,   -- 823
      .jmp 825,   -- 824
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 825
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))) (.sym "NULL" 0),   -- 826
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 827
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 828
      .br (.ne (.var "sn") (.var "ov")) 833,   -- 829
      .assign "ov" (.var "sn"),   -- 830
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 831
      .jmp 829,   -- 832
      .br (.eq (.var "ov") (.lit 1)) 836,   -- 833
      .prim "vnode_release(f)",   -- 834
      .jmp 836,   -- 835
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 836
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.sym "NULL" 0),   -- 837
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 838
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 839
      .br (.ne (.var "sn") (.var "ov")) 844,   -- 840
      .assign "ov" (.var "sn"),   -- 841
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 842
      .jmp 840,   -- 843
      .br (.eq (.var "ov") (.lit 1)) 847,   -- 844
      .prim "vnode_release(f)",   -- 845
      .jmp 847,   -- 846
      .xchg "_" (Ref.at "clive" (.var "fc")) (.lit 0),   -- 847
      .assign "pt" (.lit 0),   -- 848
      .jmp 850,   -- 849
      .br (.ne (.var "pv") (.lit 0)) 863,   -- 850
      .assign "f" (.var "pv"),   -- 851
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 852
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 853
      .br (.ne (.var "sn") (.var "ov")) 858,   -- 854
      .assign "ov" (.var "sn"),   -- 855
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 856
      .jmp 854,   -- 857
      .br (.eq (.var "ov") (.lit 1)) 861,   -- 858
      .prim "vnode_release(f)",   -- 859
      .jmp 861,   -- 860
      .assign "pv" (.lit 0),   -- 861
      .jmp 863,   -- 862
      .jmp 2   -- 863
    ]

set_option maxRecDepth 100000 in
theorem progC_eq : progC = progCL := by decide

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap progA = true := by rw [progA_eq]; decide +kernel

/-- `simOK`'s test at one concrete pc, over the literals. -/
def simAt (p : Nat) : Bool :=
  match progCL[p]? with
  | some ins => stutterOK rmap p ins || matchOK rmap progL p ins
  | none => true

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
theorem sim_chunk8 : (List.range' 800 64).all simAt = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by
  rw [progC_eq, progA_eq]
  unfold simOK
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 864 := by
    have := List.mem_range.1 hp
    have e : progCL.length = 864 := by decide +kernel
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
  exact List.all_eq_true.1 sim_chunk8 p (hmem 800 64 (by omega) (by omega))

/-! ## The theorems, of the program as the C has it -/

/-- Every state the C reaches is, through the map, one the proof covers. -/
theorem refines {s : Sys n} (h : Reach progC (init n) s) :
    ∃ s', Inv s' ∧ (∀ w i, rmap.keepW w = true → s.g w i = s'.g w i) ∧
      ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  exact ⟨s', inv_reach hr, fun w i hw => refines_word rmap he hw i,
    fun c => congrArg (fun t => t.cpu c) he⟩

theorem viewV_proj_pc (c : Cpu) : (viewV (rmap.proj c)).pc = (viewV c).pc := by
  by_cases h : inV c.pc <;> simp [viewV, RMap.proj, h]

theorem viewV_proj_id (c : Cpu) : (viewV (rmap.proj c)).id = (viewV c).id := by
  by_cases h : inV c.pc <;> simp [viewV, RMap.proj, h]

theorem keepV_locals (b : Bool) (l : String → Nat) (x : String) (hx : rmap.locals l x = l x) :
    keepV b (rmap.locals l) x = keepV b l x := by
  unfold keepV; rw [hx]

theorem keepF_locals (l : String → Nat) (x : String) (hx : rmap.locals l x = l x) :
    keepF (rmap.locals l) x = keepF l x := by
  unfold keepF; rw [hx]

theorem viewV_proj_l (c : Cpu) (x : String) (hx : rmap.keepL x = true) :
    (viewV (rmap.proj c)).l x = (viewV c).l x := by
  have e : rmap.locals c.l x = c.l x := by simp [RMap.locals, hx]
  by_cases h : inV c.pc
  · simp only [viewV, RMap.proj, h, ite_true]; exact e
  · simp only [viewV, RMap.proj, h, ite_false]; exact keepV_locals _ _ _ e

theorem viewF_proj_pc (c : Cpu) : (viewF (rmap.proj c)).pc = (viewF c).pc := by
  by_cases h : c.pc ≤ 1 <;> by_cases h' : 408 ≤ c.pc ∧ c.pc ≤ 606 <;> simp [viewF, RMap.proj, h, h']

theorem viewF_proj_id (c : Cpu) : (viewF (rmap.proj c)).id = (viewF c).id := by
  by_cases h : c.pc ≤ 1 <;> by_cases h' : 408 ≤ c.pc ∧ c.pc ≤ 606 <;> simp [viewF, RMap.proj, h, h']

theorem viewF_lo {c : Cpu} (h : c.pc ≤ 1) : viewF c = c := by simp [viewF, h]

theorem viewF_else {c : Cpu} (h : ¬ c.pc ≤ 1) (h' : ¬ (408 ≤ c.pc ∧ c.pc ≤ 606)) :
    viewF c = { pc := 2, id := c.id, l := keepF c.l } := by simp [viewF, h, h']

theorem viewF_proj_l (c : Cpu) (x : String) (hx : rmap.keepL x = true) :
    (viewF (rmap.proj c)).l x = (viewF c).l x := by
  have e : rmap.locals c.l x = c.l x := by simp [RMap.locals, hx]
  by_cases h : c.pc ≤ 1
  · rw [viewF_lo (c := rmap.proj c) h, viewF_lo h]; exact e
  · by_cases h' : 408 ≤ c.pc ∧ c.pc ≤ 606
    · rw [viewF_in (c := rmap.proj c) h', viewF_in h']; exact e
    · rw [viewF_else (c := rmap.proj c) h h', viewF_else h h']; exact keepF_locals _ _ e

/-- What a CPU holds is read from kept locals only, so the projection
does not move it. -/
theorem held_proj (c : Cpu) : held (rmap.proj c) = held c := by
  have hv : Vn.Eqv (viewV c) (viewV (rmap.proj c)) :=
    ⟨viewV_proj_pc c, viewV_proj_id c, viewV_proj_l c "at" (by simp [rmap]),
     viewV_proj_l c "c" (by simp [rmap]),
     viewV_proj_l c "cur" (by simp [rmap]),
     viewV_proj_l c "dir" (by simp [rmap]),
     viewV_proj_l c "f" (by simp [rmap]),
     viewV_proj_l c "hf" (by simp [rmap]),
     viewV_proj_l c "hv" (by simp [rmap]),
     viewV_proj_l c "m" (by simp [rmap]),
     viewV_proj_l c "mf" (by simp [rmap]),
     viewV_proj_l c "mv" (by simp [rmap]),
     viewV_proj_l c "nf" (by simp [rmap]),
     viewV_proj_l c "nm" (by simp [rmap]),
     viewV_proj_l c "ov" (by simp [rmap]),
     viewV_proj_l c "r" (by simp [rmap]),
     viewV_proj_l c "root" (by simp [rmap]),
     viewV_proj_l c "sn" (by simp [rmap]),
     viewV_proj_l c "start" (by simp [rmap]),
     viewV_proj_l c "v" (by simp [rmap]),
     viewV_proj_l c "w" (by simp [rmap]),
     viewV_proj_l c "x" (by simp [rmap]),
     fun _ h => by rw [viewV_proj_l c "e" (by simp [rmap])]; exact h,
     fun _ => by rw [viewV_proj_l c "ok" (by simp [rmap]), viewV_proj_l c "e" (by simp [rmap])],
     fun _ => by rw [viewV_proj_l c "ok" (by simp [rmap])]⟩
  have hf : Fsc.Eqv (viewF c) (viewF (rmap.proj c)) :=
    ⟨viewF_proj_pc c, viewF_proj_id c, viewF_proj_l c "bx" (by simp [rmap]),
     viewF_proj_l c "f" (by simp [rmap]),
     viewF_proj_l c "fc" (by simp [rmap]),
     viewF_proj_l c "hv" (by simp [rmap]),
     viewF_proj_l c "l" (by simp [rmap]),
     viewF_proj_l c "me" (by simp [rmap]),
     viewF_proj_l c "mv" (by simp [rmap]),
     viewF_proj_l c "nt" (by simp [rmap]),
     viewF_proj_l c "nv" (by simp [rmap]),
     viewF_proj_l c "old" (by simp [rmap]),
     viewF_proj_l c "pt" (by simp [rmap]),
     viewF_proj_l c "pv" (by simp [rmap]),
     viewF_proj_l c "root" (by simp [rmap]),
     viewF_proj_l c "self" (by simp [rmap]),
     viewF_proj_l c "src" (by simp [rmap]),
     viewF_proj_l c "tab" (by simp [rmap]),
     by rw [viewF_proj_l c "sn" (by simp [rmap]), viewF_proj_l c "ov" (by simp [rmap])],
     fun _ => viewF_proj_l c "ov" (by simp [rmap]),
     fun _ => by rw [viewF_proj_l c "ok" (by simp [rmap])]⟩
  unfold held
  rw [hv.heldV, hf.heldV]

theorem cb_eq {s s' : Sys n} (hw : ∀ w i, rmap.keepW w = true → s.g w i = s'.g w i) (w : String)
    (hk : rmap.keepW w = true) (x m : Nat) : countBelow s.g w x m = countBelow s'.g w x m :=
  countBelow_congr m (fun j _ => hw w j hk)

/-- A vnode's count is its references, in the program as the C has
it: the filesystems' own, the contexts' root and current-directory
words naming it, the open files' words, the mounts' root and covered
words, and what the CPUs hold. -/
theorem vnode_count_c {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x =
      s.g "ext" x + countBelow s.g "slot" x Fsc.SB + countBelow s.g "fv" x Vn.FB +
      countBelow s.g "mroot" x Vn.MB + countBelow s.g "mcov" x Vn.MB +
      cpuSum s.cpu (fun c => (held (rmap.abs c)).count x) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hw "vcnt" x (by simp [rmap]), hw "ext" x (by simp [rmap]), cb_eq hw "slot" (by simp [rmap]),
    cb_eq hw "fv" (by simp [rmap]), cb_eq hw "mroot" (by simp [rmap]), cb_eq hw "mcov" (by simp [rmap]),
    hi.vnode_count x hx]
  have e : cpuSum s'.cpu (fun c => (held c).count x) =
      cpuSum s.cpu (fun c => (held (rmap.abs c)).count x) := by
    unfold cpuSum
    exact congrArg List.sum (List.map_congr_left (fun c _ => by
      show (held (s'.cpu c)).count x = (held (rmap.abs (s.cpu c))).count x
      rw [hc c, held_proj]))
  rw [e]

/-- A vnode is released only when nothing names it: with its count
zero no filesystem keeps a reference of its own, no context's word, no
file's word and no mount's word names it, and no CPU holds it. -/
theorem freed_unnamed_c {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "vcnt" x = 0) :
    s.g "ext" x = 0 ∧ (∀ j, j < Fsc.SB → s.g "slot" j ≠ x) ∧ (∀ f, f < Vn.FB → s.g "fv" f ≠ x) ∧
    (∀ m, m < Vn.MB → s.g "mroot" m ≠ x ∧ s.g "mcov" m ≠ x) ∧
    ∀ c, (held (rmap.abs (s.cpu c))).count x = 0 := by
  have e := vnode_count_c h x hx
  refine ⟨by omega, fun j hj ej => ?_, fun f hf ef => ?_, fun m hm => ⟨fun em => ?_, fun em => ?_⟩, fun c => ?_⟩
  · have := countBelow_pos s.g "slot" x Fsc.SB j hj ej; omega
  · have := countBelow_pos s.g "fv" x Vn.FB f hf ef; omega
  · have := countBelow_pos s.g "mroot" x Vn.MB m hm em; omega
  · have := countBelow_pos s.g "mcov" x Vn.MB m hm em; omega
  · exact cpuSum_zero (h := fun c => (held (rmap.abs c)).count x) (by omega) c

/-- While a context's root or current-directory word, an open file's
word or a mount's root or covered word names a vnode, the vnode is not
released. -/
theorem named_live_c {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hn : (∃ j, j < Fsc.SB ∧ s.g "slot" j = x) ∨ (∃ f, f < Vn.FB ∧ s.g "fv" f = x) ∨
      (∃ m, m < Vn.MB ∧ (s.g "mroot" m = x ∨ s.g "mcov" m = x))) : 1 ≤ s.g "vcnt" x := by
  refine Nat.pos_of_ne_zero (fun hz => ?_)
  obtain ⟨-, h1, h2, h3, -⟩ := freed_unnamed_c h x hx hz
  rcases hn with ⟨j, hj, e⟩ | ⟨f, hf, e⟩ | ⟨m, hm, e | e⟩
  · exact h1 j hj e
  · exact h2 f hf e
  · exact (h3 m hm).1 e
  · exact (h3 m hm).2 e

/-- Nor while a CPU holds it: in its hand, in a walk, between a count
and a word. -/
theorem held_live_c {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x) (c : Fin n)
    (hc : x ∈ held (rmap.abs (s.cpu c))) : 1 ≤ s.g "vcnt" x := by
  refine Nat.pos_of_ne_zero (fun hz => ?_)
  have := (freed_unnamed_c h x hx hz).2.2.2.2 c
  have := List.count_pos_iff.2 hc
  omega

/-! No `sorry` beneath the theorems. -/

/-- info: 'Files.Vc.vnode_count_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vnode_count_c

/-- info: 'Files.Vc.freed_unnamed_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms freed_unnamed_c

end Files.Vc
