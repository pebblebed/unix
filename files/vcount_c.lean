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
   26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
   49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
   72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94,
   95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114,
   115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133,
   134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
   153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171,
   172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190,
   191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209,
   210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228,
   229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247,
   248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266,
   267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285,
   286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304,
   305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323,
   324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342,
   343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361,
   362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380,
   381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399,
   400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418,
   419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437,
   438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456,
   457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475,
   476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 490, 490, 490, 490, 490, 490,
   485, 486, 486, 486, 486, 486, 486, 486, 486, 487, 488, 488, 488, 490, 490, 490, 490, 490, 490,
   490, 490, 490, 490, 490, 490, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 500, 500,
   500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 500,
   500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509,
   510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528,
   529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547,
   548, 550, 550, 550, 550, 550, 550, 545, 546, 546, 546, 546, 546, 546, 546, 546, 547, 548, 548,
   548, 550, 550, 550, 550, 550, 550, 550, 550, 550, 550, 550, 550, 550, 551, 552, 553, 554, 554,
   554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554,
   554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 554, 555, 556, 557, 558, 559, 560, 561, 562,
   563, 564, 565, 566, 568, 568, 568, 568, 568, 568, 563, 564, 564, 564, 564, 564, 564, 564, 564,
   565, 566, 566, 566, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 569, 570,
   571, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572,
   572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 573, 574, 575, 576, 577,
   578, 579, 580, 581, 582, 583, 584, 585, 587, 587, 587, 587, 587, 587, 582, 583, 583, 583, 583,
   583, 583, 583, 583, 584, 585, 585, 585, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587,
   587, 587, 588, 589, 590, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591,
   591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 591, 592,
   593, 594, 595, 596, 597, 597, 597, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608,
   609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 623, 623, 623, 624,
   625, 626, 627, 628, 629, 630, 631, 631, 631, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640,
   641, 642, 642, 642, 642, 643, 644]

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
                      x == "sk" || x == "c" || x == "nd" || x == "ls" || x == "lk"
    φ := fun p => phiTable.getD p 645 }

set_option maxRecDepth 16000 in
/-- The program as a literal, so the check reads it rather than
compiling it at every instruction. -/
def progCL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 901,   -- 2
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
      .jmp 900,   -- 444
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
      .jmp 851,   -- 467
      .br (.eq (.var "op") (.lit 1)) 569,   -- 468
      .br (.ne (.var "tab") (.lit 0)) 568,   -- 469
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
      .jmp 561,   -- 480
      .jmp 482,   -- 481
      .assign "l" (.var "src"),   -- 482
      .assign "me" .cpu,   -- 483
      .load "self" (Ref.at "current" (.var "me")),   -- 484
      .br .tt 521,   -- 485
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 486
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 490,   -- 487
      .jmp 521,   -- 488
      .jmp 490,   -- 489
      .load "st" (Ref.at "state" (.var "old")),   -- 490
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 494,   -- 491
      .prim "pause",   -- 492
      .jmp 520,   -- 493
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 494
      .prim "preempt_disable",   -- 495
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 496
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 497
      .br (.ne (.var "sv") (.var "tk")) 502,   -- 498
      .prim "pause",   -- 499
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 500
      .jmp 498,   -- 501
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 502
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 503
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 509,   -- 504
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 505
      .prim "preempt_enable",   -- 506
      .jmp 521,   -- 507
      .jmp 520,   -- 508
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 509
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 510
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 511
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 512
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 513
      .load "st2" (Ref.at "state" (.var "self")),   -- 514
      .br (.eq (.var "st2") (.lit 0)) 519,   -- 515
      .prim "pause",   -- 516
      .load "st2" (Ref.at "state" (.var "self")),   -- 517
      .jmp 515,   -- 518
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 519
      .jmp 485,   -- 520
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 0))),   -- 521
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 522
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "f"),   -- 523
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 1))),   -- 524
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 525
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "f"),   -- 526
      .load "e" (Ref.at "umask" (.var "src")),   -- 527
      .store (Ref.at "umask" (.var "nt")) (.var "e"),   -- 528
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 529
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 530
      .br (.eq (.var "lw") (.lit 0)) 534,   -- 531
      .jmp 561,   -- 532
      .jmp 534,   -- 533
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 534
      .prim "preempt_disable",   -- 535
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 536
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 537
      .br (.ne (.var "sv") (.var "tk")) 542,   -- 538
      .prim "pause",   -- 539
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 540
      .jmp 538,   -- 541
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 542
      .br (.eq (.var "cnt") (.lit 0)) 546,   -- 543
      .assign "more" (.lit 0),   -- 544
      .jmp 556,   -- 545
      .choose "t" (.lit 5),   -- 546
      .load "lm" (Ref.at "onts" (.var "t")),   -- 547
      .br (.ne (.var "lm") (.var "l")) 552,   -- 548
      .choose "t" (.lit 5),   -- 549
      .load "lm" (Ref.at "onts" (.var "t")),   -- 550
      .jmp 548,   -- 551
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 552
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 553
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 554
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 555
      .br (.eq (.var "more") (.lit 0)) 559,   -- 556
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 557
      .jmp 559,   -- 558
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 559
      .prim "preempt_enable",   -- 560
      .br (.ne (.var "nt") (.lit 0)) 567,   -- 561
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 562
      .br (.ne (.var "bx") (.lit 0)) 566,   -- 563
      .assign "pt" (.var "nt"),   -- 564
      .jmp 566,   -- 565
      .jmp 567,   -- 566
      .jmp 568,   -- 567
      .jmp 851,   -- 568
      .br (.eq (.var "op") (.lit 2)) 579,   -- 569
      .br (.ne (.var "tab") (.lit 0)) 578,   -- 570
      .assign "fc" (.var "tab"),   -- 571
      .fetchAdd "_" (Ref.at "refs" (.var "fc")) (.lit 1),   -- 572
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 573
      .br (.ne (.var "bx") (.lit 0)) 577,   -- 574
      .assign "pt" (.var "tab"),   -- 575
      .jmp 577,   -- 576
      .jmp 578,   -- 577
      .jmp 851,   -- 578
      .br (.eq (.var "op") (.lit 3)) 584,   -- 579
      .br (.eq (.var "tab") (.lit 0)) 583,   -- 580
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 581
      .jmp 583,   -- 582
      .jmp 851,   -- 583
      .br (.eq (.var "op") (.lit 4)) 590,   -- 584
      .br (.ne (.var "tab") (.lit 0)) 589,   -- 585
      .assign "pt" (.var "tab"),   -- 586
      .assign "tab" (.lit 0),   -- 587
      .jmp 589,   -- 588
      .jmp 851,   -- 589
      .br (.eq (.var "op") (.lit 5)) 600,   -- 590
      .br (.eq (.var "hv") (.lit 0)) 599,   -- 591
      .choose "mv" (.lit 3),   -- 592
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 593
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 594
      .br (.eq (.var "ok") (.lit 0)) 598,   -- 595
      .assign "hv" (.var "mv"),   -- 596
      .jmp 598,   -- 597
      .jmp 599,   -- 598
      .jmp 851,   -- 599
      .br (.eq (.var "op") (.lit 6)) 679,   -- 600
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 678,   -- 601
      .assign "fc" (.var "tab"),   -- 602
      .assign "l" (.var "fc"),   -- 603
      .assign "me" .cpu,   -- 604
      .load "self" (Ref.at "current" (.var "me")),   -- 605
      .br .tt 642,   -- 606
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 607
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 611,   -- 608
      .jmp 642,   -- 609
      .jmp 611,   -- 610
      .load "st" (Ref.at "state" (.var "old")),   -- 611
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 615,   -- 612
      .prim "pause",   -- 613
      .jmp 641,   -- 614
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 615
      .prim "preempt_disable",   -- 616
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 617
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 618
      .br (.ne (.var "sv") (.var "tk")) 623,   -- 619
      .prim "pause",   -- 620
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 621
      .jmp 619,   -- 622
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 623
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 624
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 630,   -- 625
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 626
      .prim "preempt_enable",   -- 627
      .jmp 642,   -- 628
      .jmp 641,   -- 629
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 630
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 631
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 632
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 633
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 634
      .load "st2" (Ref.at "state" (.var "self")),   -- 635
      .br (.eq (.var "st2") (.lit 0)) 640,   -- 636
      .prim "pause",   -- 637
      .load "st2" (Ref.at "state" (.var "self")),   -- 638
      .jmp 636,   -- 639
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 640
      .jmp 606,   -- 641
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 642
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 643
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 644
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 645
      .br (.eq (.var "lw") (.lit 0)) 649,   -- 646
      .jmp 676,   -- 647
      .jmp 649,   -- 648
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 649
      .prim "preempt_disable",   -- 650
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 651
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 652
      .br (.ne (.var "sv") (.var "tk")) 657,   -- 653
      .prim "pause",   -- 654
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 655
      .jmp 653,   -- 656
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 657
      .br (.eq (.var "cnt") (.lit 0)) 661,   -- 658
      .assign "more" (.lit 0),   -- 659
      .jmp 671,   -- 660
      .choose "t" (.lit 5),   -- 661
      .load "lm" (Ref.at "onts" (.var "t")),   -- 662
      .br (.ne (.var "lm") (.var "l")) 667,   -- 663
      .choose "t" (.lit 5),   -- 664
      .load "lm" (Ref.at "onts" (.var "t")),   -- 665
      .jmp 663,   -- 666
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 667
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 668
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 669
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 670
      .br (.eq (.var "more") (.lit 0)) 674,   -- 671
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 672
      .jmp 674,   -- 673
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 674
      .prim "preempt_enable",   -- 675
      .assign "hv" (.var "f"),   -- 676
      .jmp 678,   -- 677
      .jmp 851,   -- 678
      .br (.eq (.var "op") (.lit 7)) 758,   -- 679
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 757,   -- 680
      .assign "fc" (.var "tab"),   -- 681
      .assign "l" (.var "fc"),   -- 682
      .assign "me" .cpu,   -- 683
      .load "self" (Ref.at "current" (.var "me")),   -- 684
      .br .tt 721,   -- 685
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 686
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 690,   -- 687
      .jmp 721,   -- 688
      .jmp 690,   -- 689
      .load "st" (Ref.at "state" (.var "old")),   -- 690
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 694,   -- 691
      .prim "pause",   -- 692
      .jmp 720,   -- 693
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 694
      .prim "preempt_disable",   -- 695
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 696
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 697
      .br (.ne (.var "sv") (.var "tk")) 702,   -- 698
      .prim "pause",   -- 699
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 700
      .jmp 698,   -- 701
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 702
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 703
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 709,   -- 704
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 705
      .prim "preempt_enable",   -- 706
      .jmp 721,   -- 707
      .jmp 720,   -- 708
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 709
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 710
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 711
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 712
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 713
      .load "st2" (Ref.at "state" (.var "self")),   -- 714
      .br (.eq (.var "st2") (.lit 0)) 719,   -- 715
      .prim "pause",   -- 716
      .load "st2" (Ref.at "state" (.var "self")),   -- 717
      .jmp 715,   -- 718
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 719
      .jmp 685,   -- 720
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 721
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 722
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 723
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 724
      .br (.eq (.var "lw") (.lit 0)) 728,   -- 725
      .jmp 755,   -- 726
      .jmp 728,   -- 727
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 728
      .prim "preempt_disable",   -- 729
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 730
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 731
      .br (.ne (.var "sv") (.var "tk")) 736,   -- 732
      .prim "pause",   -- 733
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 734
      .jmp 732,   -- 735
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 736
      .br (.eq (.var "cnt") (.lit 0)) 740,   -- 737
      .assign "more" (.lit 0),   -- 738
      .jmp 750,   -- 739
      .choose "t" (.lit 5),   -- 740
      .load "lm" (Ref.at "onts" (.var "t")),   -- 741
      .br (.ne (.var "lm") (.var "l")) 746,   -- 742
      .choose "t" (.lit 5),   -- 743
      .load "lm" (Ref.at "onts" (.var "t")),   -- 744
      .jmp 742,   -- 745
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 746
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 747
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 748
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 749
      .br (.eq (.var "more") (.lit 0)) 753,   -- 750
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 751
      .jmp 753,   -- 752
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 753
      .prim "preempt_enable",   -- 754
      .assign "hv" (.var "f"),   -- 755
      .jmp 757,   -- 756
      .jmp 851,   -- 757
      .br (.eq (.var "op") (.lit 8)) 847,   -- 758
      .br (.and (.ne (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 846,   -- 759
      .assign "fc" (.var "tab"),   -- 760
      .assign "nv" (.var "hv"),   -- 761
      .assign "l" (.var "fc"),   -- 762
      .assign "me" .cpu,   -- 763
      .load "self" (Ref.at "current" (.var "me")),   -- 764
      .br .tt 801,   -- 765
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 766
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 770,   -- 767
      .jmp 801,   -- 768
      .jmp 770,   -- 769
      .load "st" (Ref.at "state" (.var "old")),   -- 770
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 774,   -- 771
      .prim "pause",   -- 772
      .jmp 800,   -- 773
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 774
      .prim "preempt_disable",   -- 775
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 776
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 777
      .br (.ne (.var "sv") (.var "tk")) 782,   -- 778
      .prim "pause",   -- 779
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 780
      .jmp 778,   -- 781
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 782
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 783
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 789,   -- 784
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 785
      .prim "preempt_enable",   -- 786
      .jmp 801,   -- 787
      .jmp 800,   -- 788
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 789
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 790
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 791
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 792
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 793
      .load "st2" (Ref.at "state" (.var "self")),   -- 794
      .br (.eq (.var "st2") (.lit 0)) 799,   -- 795
      .prim "pause",   -- 796
      .load "st2" (Ref.at "state" (.var "self")),   -- 797
      .jmp 795,   -- 798
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 799
      .jmp 765,   -- 800
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 801
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.var "nv"),   -- 802
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 803
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 804
      .br (.eq (.var "lw") (.lit 0)) 808,   -- 805
      .jmp 835,   -- 806
      .jmp 808,   -- 807
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 808
      .prim "preempt_disable",   -- 809
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 810
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 811
      .br (.ne (.var "sv") (.var "tk")) 816,   -- 812
      .prim "pause",   -- 813
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 814
      .jmp 812,   -- 815
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 816
      .br (.eq (.var "cnt") (.lit 0)) 820,   -- 817
      .assign "more" (.lit 0),   -- 818
      .jmp 830,   -- 819
      .choose "t" (.lit 5),   -- 820
      .load "lm" (Ref.at "onts" (.var "t")),   -- 821
      .br (.ne (.var "lm") (.var "l")) 826,   -- 822
      .choose "t" (.lit 5),   -- 823
      .load "lm" (Ref.at "onts" (.var "t")),   -- 824
      .jmp 822,   -- 825
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 826
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 827
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 828
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 829
      .br (.eq (.var "more") (.lit 0)) 833,   -- 830
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 831
      .jmp 833,   -- 832
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 833
      .prim "preempt_enable",   -- 834
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 835
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 836
      .br (.ne (.var "sn") (.var "ov")) 841,   -- 837
      .assign "ov" (.var "sn"),   -- 838
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 839
      .jmp 837,   -- 840
      .br (.eq (.var "ov") (.lit 1)) 844,   -- 841
      .prim "vnode_release(f)",   -- 842
      .jmp 844,   -- 843
      .assign "hv" (.lit 0),   -- 844
      .jmp 846,   -- 845
      .jmp 851,   -- 846
      .br (.ne (.var "hv") (.lit 0)) 851,   -- 847
      .assign "pv" (.var "hv"),   -- 848
      .assign "hv" (.lit 0),   -- 849
      .jmp 851,   -- 850
      .br (.ne (.var "pt") (.lit 0)) 887,   -- 851
      .assign "fc" (.var "pt"),   -- 852
      .load "ov" (Ref.at "refs" (.var "fc")),   -- 853
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 854
      .br (.ne (.var "sn") (.var "ov")) 859,   -- 855
      .assign "ov" (.var "sn"),   -- 856
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 857
      .jmp 855,   -- 858
      .br (.ne (.var "ov") (.lit 1)) 862,   -- 859
      .jmp 885,   -- 860
      .jmp 862,   -- 861
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 862
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))) (.sym "NULL" 0),   -- 863
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 864
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 865
      .br (.ne (.var "sn") (.var "ov")) 870,   -- 866
      .assign "ov" (.var "sn"),   -- 867
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 868
      .jmp 866,   -- 869
      .br (.eq (.var "ov") (.lit 1)) 873,   -- 870
      .prim "vnode_release(f)",   -- 871
      .jmp 873,   -- 872
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 873
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.sym "NULL" 0),   -- 874
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 875
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 876
      .br (.ne (.var "sn") (.var "ov")) 881,   -- 877
      .assign "ov" (.var "sn"),   -- 878
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 879
      .jmp 877,   -- 880
      .br (.eq (.var "ov") (.lit 1)) 884,   -- 881
      .prim "vnode_release(f)",   -- 882
      .jmp 884,   -- 883
      .xchg "_" (Ref.at "clive" (.var "fc")) (.lit 0),   -- 884
      .assign "pt" (.lit 0),   -- 885
      .jmp 887,   -- 886
      .br (.ne (.var "pv") (.lit 0)) 900,   -- 887
      .assign "f" (.var "pv"),   -- 888
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 889
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 890
      .br (.ne (.var "sn") (.var "ov")) 895,   -- 891
      .assign "ov" (.var "sn"),   -- 892
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 893
      .jmp 891,   -- 894
      .br (.eq (.var "ov") (.lit 1)) 898,   -- 895
      .prim "vnode_release(f)",   -- 896
      .jmp 898,   -- 897
      .assign "pv" (.lit 0),   -- 898
      .jmp 900,   -- 899
      .jmp 2   -- 900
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
theorem sim_chunk8 : (List.range' 800 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk9 : (List.range' 900 1).all simAt = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by
  rw [progC_eq, progA_eq]
  unfold simOK
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 901 := by
    have := List.mem_range.1 hp
    have e : progCL.length = 901 := by decide +kernel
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
  exact List.all_eq_true.1 sim_chunk9 p (hmem 900 1 (by omega) (by omega))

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
  by_cases h : c.pc ≤ 1 <;> by_cases h' : 445 ≤ c.pc ∧ c.pc ≤ 643 <;> simp [viewF, RMap.proj, h, h']

theorem viewF_proj_id (c : Cpu) : (viewF (rmap.proj c)).id = (viewF c).id := by
  by_cases h : c.pc ≤ 1 <;> by_cases h' : 445 ≤ c.pc ∧ c.pc ≤ 643 <;> simp [viewF, RMap.proj, h, h']

theorem viewF_lo {c : Cpu} (h : c.pc ≤ 1) : viewF c = c := by simp [viewF, h]

theorem viewF_else {c : Cpu} (h : ¬ c.pc ≤ 1) (h' : ¬ (445 ≤ c.pc ∧ c.pc ≤ 643)) :
    viewF c = { pc := 2, id := c.id, l := keepF c.l } := by simp [viewF, h, h']

theorem viewF_proj_l (c : Cpu) (x : String) (hx : rmap.keepL x = true) :
    (viewF (rmap.proj c)).l x = (viewF c).l x := by
  have e : rmap.locals c.l x = c.l x := by simp [RMap.locals, hx]
  by_cases h : c.pc ≤ 1
  · rw [viewF_lo (c := rmap.proj c) h, viewF_lo h]; exact e
  · by_cases h' : 445 ≤ c.pc ∧ c.pc ≤ 643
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
     viewV_proj_l c "ls" (by simp [rmap]),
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
