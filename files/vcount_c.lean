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
   440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458,
   459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477,
   478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496,
   497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515,
   516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534,
   535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553,
   554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572,
   573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591,
   592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610,
   611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629,
   630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 648, 648,
   648, 648, 648, 648, 643, 644, 644, 644, 644, 644, 644, 644, 644, 645, 646, 646, 646, 648, 648,
   648, 648, 648, 648, 648, 648, 648, 648, 648, 648, 648, 649, 650, 651, 652, 653, 654, 655, 656,
   657, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658,
   658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 659, 660, 661, 662, 663,
   664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682,
   683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701,
   702, 703, 704, 705, 706, 708, 708, 708, 708, 708, 708, 703, 704, 704, 704, 704, 704, 704, 704,
   704, 705, 706, 706, 706, 708, 708, 708, 708, 708, 708, 708, 708, 708, 708, 708, 708, 708, 709,
   710, 711, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712,
   712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 712, 713, 714, 715, 716,
   717, 718, 719, 720, 721, 722, 723, 724, 726, 726, 726, 726, 726, 726, 721, 722, 722, 722, 722,
   722, 722, 722, 722, 723, 724, 724, 724, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726, 726,
   726, 726, 727, 728, 729, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730,
   730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 730, 731,
   732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 745, 745, 745, 745, 745, 745, 740,
   741, 741, 741, 741, 741, 741, 741, 741, 742, 743, 743, 743, 745, 745, 745, 745, 745, 745, 745,
   745, 745, 745, 745, 745, 745, 746, 747, 748, 749, 749, 749, 749, 749, 749, 749, 749, 749, 749,
   749, 749, 749, 749, 749, 749, 749, 749, 749, 749, 749, 749, 749, 749, 749, 749, 749, 749, 749,
   749, 749, 749, 750, 751, 752, 753, 754, 755, 755, 755, 755, 756, 757, 758, 759, 760, 761, 762,
   763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781,
   781, 781, 781, 782, 783, 784, 785, 786, 787, 788, 789, 789, 789, 789, 790, 791, 792, 793, 794,
   795, 796, 797, 798, 799, 800, 800, 800, 800, 801, 802]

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
    φ := fun p => phiTable.getD p 803 }

set_option maxRecDepth 16000 in
/-- The program as a literal, so the check reads it rather than
compiling it at every instruction. -/
def progCL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 1059,   -- 2
      .assign "f" (.lit 0),   -- 3
      .choose "side" (.lit 2),   -- 4
      .br (.eq (.var "side") (.lit 0)) 603,   -- 5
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
      .jmp 602,   -- 16
      .br (.eq (.var "op") (.lit 1)) 24,   -- 17
      .br (.ne (.var "hv") (.lit 0)) 23,   -- 18
      .assign "v" (.var "hv"),   -- 19
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 20
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 21
      .jmp 23,   -- 22
      .jmp 602,   -- 23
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
      .jmp 602,   -- 36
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
      .jmp 602,   -- 51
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
      .jmp 602,   -- 99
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
      .jmp 602,   -- 112
      .br (.eq (.var "op") (.lit 6)) 120,   -- 113
      .br (.ne (.var "hf") (.lit 0)) 119,   -- 114
      .assign "f" (.var "hf"),   -- 115
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 116
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 117
      .jmp 119,   -- 118
      .jmp 602,   -- 119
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
      .jmp 602,   -- 132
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
      .jmp 602,   -- 161
      .br (.eq (.var "op") (.lit 9)) 172,   -- 162
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 171,   -- 163
      .assign "f" (.var "hf"),   -- 164
      .load "x" (Ref.at "fv" (.var "f")),   -- 165
      .br (.ne (.var "x") (.sym "NULL" 0)) 169,   -- 166
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 167
      .jmp 169,   -- 168
      .assign "hv" (.var "x"),   -- 169
      .jmp 171,   -- 170
      .jmp 602,   -- 171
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
      .jmp 602,   -- 216
      .br (.eq (.var "op") (.lit 11)) 227,   -- 217
      .br (.eq (.var "hv") (.lit 0)) 226,   -- 218
      .choose "m" (.lit 3),   -- 219
      .load "x" (Ref.at "mroot" (.var "m")),   -- 220
      .br (.ne (.var "x") (.sym "NULL" 0)) 224,   -- 221
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 222
      .jmp 224,   -- 223
      .assign "hv" (.var "x"),   -- 224
      .jmp 226,   -- 225
      .jmp 602,   -- 226
      .br (.eq (.var "op") (.lit 12)) 237,   -- 227
      .br (.eq (.var "hv") (.lit 0)) 236,   -- 228
      .choose "m" (.lit 3),   -- 229
      .load "x" (Ref.at "mcov" (.var "m")),   -- 230
      .br (.ne (.var "x") (.sym "NULL" 0)) 234,   -- 231
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 232
      .jmp 234,   -- 233
      .assign "hv" (.var "x"),   -- 234
      .jmp 236,   -- 235
      .jmp 602,   -- 236
      .br (.eq (.var "op") (.lit 13)) 446,   -- 237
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
      .br (.ne (.var "root") (.sym "NULL" 0)) 428,   -- 265
      .assign "cur" (.var "start"),   -- 266
      .choose "wk" (.lit 2),   -- 267
      .br (.ne (.var "wk") (.lit 0)) 281,   -- 268
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 269
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 270
      .br (.ne (.var "sn") (.var "ov")) 275,   -- 271
      .assign "ov" (.var "sn"),   -- 272
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 273
      .jmp 271,   -- 274
      .br (.eq (.var "ov") (.lit 1)) 278,   -- 275
      .prim "vnode_release(cur)",   -- 276
      .jmp 278,   -- 277
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 278
      .assign "cur" (.var "root"),   -- 279
      .jmp 281,   -- 280
      .br .tt 418,   -- 281
      .choose "wk" (.lit 5),   -- 282
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 288,   -- 283
      .assign "w" (.var "cur"),   -- 284
      .assign "r" (.lit 0),   -- 285
      .jmp 418,   -- 286
      .jmp 288,   -- 287
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 301,   -- 288
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 289
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 290
      .br (.ne (.var "sn") (.var "ov")) 295,   -- 291
      .assign "ov" (.var "sn"),   -- 292
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 293
      .jmp 291,   -- 294
      .br (.eq (.var "ov") (.lit 1)) 298,   -- 295
      .prim "vnode_release(cur)",   -- 296
      .jmp 298,   -- 297
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 298
      .jmp 418,   -- 299
      .jmp 301,   -- 300
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 314,   -- 301
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 302
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 303
      .br (.ne (.var "sn") (.var "ov")) 308,   -- 304
      .assign "ov" (.var "sn"),   -- 305
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 306
      .jmp 304,   -- 307
      .br (.eq (.var "ov") (.lit 1)) 311,   -- 308
      .prim "vnode_release(cur)",   -- 309
      .jmp 311,   -- 310
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 311
      .jmp 418,   -- 312
      .jmp 314,   -- 313
      .assign "dir" (.var "cur"),   -- 314
      .choose "sk" (.lit 4),   -- 315
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 329,   -- 316
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 317
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 318
      .br (.ne (.var "sn") (.var "ov")) 323,   -- 319
      .assign "ov" (.var "sn"),   -- 320
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 321
      .jmp 319,   -- 322
      .br (.eq (.var "ov") (.lit 1)) 326,   -- 323
      .prim "vnode_release(dir)",   -- 324
      .jmp 326,   -- 325
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 326
      .jmp 396,   -- 327
      .jmp 329,   -- 328
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 334,   -- 329
      .assign "w" (.var "dir"),   -- 330
      .assign "r" (.lit 0),   -- 331
      .jmp 396,   -- 332
      .jmp 334,   -- 333
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 358,   -- 334
      .choose "m" (.lit 3),   -- 335
      .br (.ne (.var "m") (.sym "NULL" 0)) 357,   -- 336
      .load "x" (Ref.at "mcov" (.var "m")),   -- 337
      .br (.ne (.var "x") (.sym "NULL" 0)) 341,   -- 338
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 339
      .jmp 341,   -- 340
      .assign "c" (.var "x"),   -- 341
      .br (.ne (.var "c") (.sym "NULL" 0)) 355,   -- 342
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 343
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 344
      .br (.ne (.var "sn") (.var "ov")) 349,   -- 345
      .assign "ov" (.var "sn"),   -- 346
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 347
      .jmp 345,   -- 348
      .br (.eq (.var "ov") (.lit 1)) 352,   -- 349
      .prim "vnode_release(dir)",   -- 350
      .jmp 352,   -- 351
      .assign "dir" (.var "c"),   -- 352
      .choose "m" (.lit 3),   -- 353
      .jmp 356,   -- 354
      .assign "m" (.sym "NULL" 0),   -- 355
      .jmp 336,   -- 356
      .jmp 358,   -- 357
      .choose "w" (.lit 4),   -- 358
      .br (.ne (.var "w") (.lit 0)) 363,   -- 359
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 360
      .assign "r" (.lit 0),   -- 361
      .jmp 364,   -- 362
      .assign "r" (.lit 1),   -- 363
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 364
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 365
      .br (.ne (.var "sn") (.var "ov")) 370,   -- 366
      .assign "ov" (.var "sn"),   -- 367
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 368
      .jmp 366,   -- 369
      .br (.eq (.var "ov") (.lit 1)) 373,   -- 370
      .prim "vnode_release(dir)",   -- 371
      .jmp 373,   -- 372
      .br (.ne (.var "r") (.lit 0)) 376,   -- 373
      .jmp 396,   -- 374
      .jmp 376,   -- 375
      .choose "m" (.lit 3),   -- 376
      .br (.ne (.var "m") (.sym "NULL" 0)) 396,   -- 377
      .load "x" (Ref.at "mroot" (.var "m")),   -- 378
      .br (.ne (.var "x") (.sym "NULL" 0)) 382,   -- 379
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 380
      .jmp 382,   -- 381
      .assign "c" (.var "x"),   -- 382
      .br (.ne (.var "c") (.sym "NULL" 0)) 395,   -- 383
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 384
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 385
      .br (.ne (.var "sn") (.var "ov")) 390,   -- 386
      .assign "ov" (.var "sn"),   -- 387
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 388
      .jmp 386,   -- 389
      .br (.eq (.var "ov") (.lit 1)) 393,   -- 390
      .prim "vnode_release(w)",   -- 391
      .jmp 393,   -- 392
      .assign "w" (.var "c"),   -- 393
      .jmp 395,   -- 394
      .jmp 396,   -- 395
      .br (.ne (.var "r") (.lit 0)) 399,   -- 396
      .jmp 418,   -- 397
      .jmp 399,   -- 398
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 416,   -- 399
      .choose "nd" (.lit 2),   -- 400
      .br (.ne (.var "nd") (.lit 0)) 414,   -- 401
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 402
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 403
      .br (.ne (.var "sn") (.var "ov")) 408,   -- 404
      .assign "ov" (.var "sn"),   -- 405
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 406
      .jmp 404,   -- 407
      .br (.eq (.var "ov") (.lit 1)) 411,   -- 408
      .prim "vnode_release(w)",   -- 409
      .jmp 411,   -- 410
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 411
      .jmp 418,   -- 412
      .jmp 415,   -- 413
      .jmp 418,   -- 414
      .jmp 416,   -- 415
      .assign "cur" (.var "w"),   -- 416
      .jmp 281,   -- 417
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 418
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 419
      .br (.ne (.var "sn") (.var "ov")) 424,   -- 420
      .assign "ov" (.var "sn"),   -- 421
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 422
      .jmp 420,   -- 423
      .br (.eq (.var "ov") (.lit 1)) 427,   -- 424
      .prim "vnode_release(root)",   -- 425
      .jmp 427,   -- 426
      .jmp 429,   -- 427
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 428
      .br (.ne (.var "ls") (.sym "NULL" 0)) 442,   -- 429
      .assign "v" (.var "hv"),   -- 430
      .assign "hv" (.lit 0),   -- 431
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 432
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 433
      .br (.ne (.var "sn") (.var "ov")) 438,   -- 434
      .assign "ov" (.var "sn"),   -- 435
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 436
      .jmp 434,   -- 437
      .br (.eq (.var "ov") (.lit 1)) 441,   -- 438
      .prim "vnode_release(v)",   -- 439
      .jmp 441,   -- 440
      .jmp 442,   -- 441
      .br (.eq (.var "r") (.lit 0)) 445,   -- 442
      .assign "hv" (.var "w"),   -- 443
      .jmp 445,   -- 444
      .jmp 602,   -- 445
      .br (.ne (.var "hv") (.lit 0)) 602,   -- 446
      .assign "v" (.var "hv"),   -- 447
      .choose "root" (.lit 4),   -- 448
      .br (.ne (.var "root") (.lit 0)) 452,   -- 449
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 450
      .jmp 452,   -- 451
      .br (.ne (.var "root") (.sym "NULL" 0)) 600,   -- 452
      .assign "cur" (.var "v"),   -- 453
      .fetchAdd "_" (Ref.at "vcnt" (.var "cur")) (.lit 1),   -- 454
      .assign "r" (.lit 0),   -- 455
      .br (.ne (.var "cur") (.var "root")) 581,   -- 456
      .assign "dir" (.var "cur"),   -- 457
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 458
      .choose "sk" (.lit 4),   -- 459
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 473,   -- 460
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 461
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 462
      .br (.ne (.var "sn") (.var "ov")) 467,   -- 463
      .assign "ov" (.var "sn"),   -- 464
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 465
      .jmp 463,   -- 466
      .br (.eq (.var "ov") (.lit 1)) 470,   -- 467
      .prim "vnode_release(dir)",   -- 468
      .jmp 470,   -- 469
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 470
      .jmp 540,   -- 471
      .jmp 473,   -- 472
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 478,   -- 473
      .assign "w" (.var "dir"),   -- 474
      .assign "r" (.lit 0),   -- 475
      .jmp 540,   -- 476
      .jmp 478,   -- 477
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 502,   -- 478
      .choose "m" (.lit 3),   -- 479
      .br (.ne (.var "m") (.sym "NULL" 0)) 501,   -- 480
      .load "x" (Ref.at "mcov" (.var "m")),   -- 481
      .br (.ne (.var "x") (.sym "NULL" 0)) 485,   -- 482
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 483
      .jmp 485,   -- 484
      .assign "c" (.var "x"),   -- 485
      .br (.ne (.var "c") (.sym "NULL" 0)) 499,   -- 486
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 487
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 488
      .br (.ne (.var "sn") (.var "ov")) 493,   -- 489
      .assign "ov" (.var "sn"),   -- 490
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 491
      .jmp 489,   -- 492
      .br (.eq (.var "ov") (.lit 1)) 496,   -- 493
      .prim "vnode_release(dir)",   -- 494
      .jmp 496,   -- 495
      .assign "dir" (.var "c"),   -- 496
      .choose "m" (.lit 3),   -- 497
      .jmp 500,   -- 498
      .assign "m" (.sym "NULL" 0),   -- 499
      .jmp 480,   -- 500
      .jmp 502,   -- 501
      .choose "w" (.lit 4),   -- 502
      .br (.ne (.var "w") (.lit 0)) 507,   -- 503
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 504
      .assign "r" (.lit 0),   -- 505
      .jmp 508,   -- 506
      .assign "r" (.lit 1),   -- 507
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 508
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 509
      .br (.ne (.var "sn") (.var "ov")) 514,   -- 510
      .assign "ov" (.var "sn"),   -- 511
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 512
      .jmp 510,   -- 513
      .br (.eq (.var "ov") (.lit 1)) 517,   -- 514
      .prim "vnode_release(dir)",   -- 515
      .jmp 517,   -- 516
      .br (.ne (.var "r") (.lit 0)) 520,   -- 517
      .jmp 540,   -- 518
      .jmp 520,   -- 519
      .choose "m" (.lit 3),   -- 520
      .br (.ne (.var "m") (.sym "NULL" 0)) 540,   -- 521
      .load "x" (Ref.at "mroot" (.var "m")),   -- 522
      .br (.ne (.var "x") (.sym "NULL" 0)) 526,   -- 523
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 524
      .jmp 526,   -- 525
      .assign "c" (.var "x"),   -- 526
      .br (.ne (.var "c") (.sym "NULL" 0)) 539,   -- 527
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 528
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 529
      .br (.ne (.var "sn") (.var "ov")) 534,   -- 530
      .assign "ov" (.var "sn"),   -- 531
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 532
      .jmp 530,   -- 533
      .br (.eq (.var "ov") (.lit 1)) 537,   -- 534
      .prim "vnode_release(w)",   -- 535
      .jmp 537,   -- 536
      .assign "w" (.var "c"),   -- 537
      .jmp 539,   -- 538
      .jmp 540,   -- 539
      .br (.ne (.var "r") (.lit 0)) 543,   -- 540
      .jmp 581,   -- 541
      .jmp 543,   -- 542
      .choose "r" (.lit 2),   -- 543
      .br (.ne (.var "r") (.lit 0)) 556,   -- 544
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 545
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 546
      .br (.ne (.var "sn") (.var "ov")) 551,   -- 547
      .assign "ov" (.var "sn"),   -- 548
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 549
      .jmp 547,   -- 550
      .br (.eq (.var "ov") (.lit 1)) 554,   -- 551
      .prim "vnode_release(w)",   -- 552
      .jmp 554,   -- 553
      .jmp 581,   -- 554
      .jmp 556,   -- 555
      .choose "nd" (.lit 2),   -- 556
      .br (.ne (.var "nd") (.lit 0)) 570,   -- 557
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 558
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 559
      .br (.ne (.var "sn") (.var "ov")) 564,   -- 560
      .assign "ov" (.var "sn"),   -- 561
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 562
      .jmp 560,   -- 563
      .br (.eq (.var "ov") (.lit 1)) 567,   -- 564
      .prim "vnode_release(w)",   -- 565
      .jmp 567,   -- 566
      .assign "r" (.sym "ERR(ERANGE)" 1),   -- 567
      .jmp 581,   -- 568
      .jmp 570,   -- 569
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 570
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 571
      .br (.ne (.var "sn") (.var "ov")) 576,   -- 572
      .assign "ov" (.var "sn"),   -- 573
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 574
      .jmp 572,   -- 575
      .br (.eq (.var "ov") (.lit 1)) 579,   -- 576
      .prim "vnode_release(cur)",   -- 577
      .jmp 579,   -- 578
      .assign "cur" (.var "w"),   -- 579
      .jmp 456,   -- 580
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 581
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 582
      .br (.ne (.var "sn") (.var "ov")) 587,   -- 583
      .assign "ov" (.var "sn"),   -- 584
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 585
      .jmp 583,   -- 586
      .br (.eq (.var "ov") (.lit 1)) 590,   -- 587
      .prim "vnode_release(cur)",   -- 588
      .jmp 590,   -- 589
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 590
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 591
      .br (.ne (.var "sn") (.var "ov")) 596,   -- 592
      .assign "ov" (.var "sn"),   -- 593
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 594
      .jmp 592,   -- 595
      .br (.eq (.var "ov") (.lit 1)) 599,   -- 596
      .prim "vnode_release(root)",   -- 597
      .jmp 599,   -- 598
      .jmp 601,   -- 599
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 600
      .jmp 602,   -- 601
      .jmp 1058,   -- 602
      .choose "op" (.lit 10),   -- 603
      .br (.eq (.var "op") (.lit 0)) 626,   -- 604
      .br (.and (.eq (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 625,   -- 605
      .assign "root" (.var "hv"),   -- 606
      .choose "nt" (.lit 4),   -- 607
      .br (.ne (.var "nt") (.lit 0)) 615,   -- 608
      .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 609
      .br (.eq (.var "ok") (.lit 0)) 613,   -- 610
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 611
      .jmp 614,   -- 612
      .assign "nt" (.lit 0),   -- 613
      .jmp 615,   -- 614
      .br (.eq (.var "nt") (.sym "NULL" 0)) 618,   -- 615
      .jmp 623,   -- 616
      .jmp 618,   -- 617
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 618
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "root"),   -- 619
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 620
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "root"),   -- 621
      .store (Ref.at "umask" (.var "nt")) (.sym "022" 18),   -- 622
      .assign "tab" (.var "nt"),   -- 623
      .jmp 625,   -- 624
      .jmp 1009,   -- 625
      .br (.eq (.var "op") (.lit 1)) 727,   -- 626
      .br (.ne (.var "tab") (.lit 0)) 726,   -- 627
      .assign "src" (.var "tab"),   -- 628
      .choose "nt" (.lit 4),   -- 629
      .br (.ne (.var "nt") (.lit 0)) 637,   -- 630
      .cas "ok" (Ref.at "clive" (.var "nt")) (.lit 0) (.lit 1),   -- 631
      .br (.eq (.var "ok") (.lit 0)) 635,   -- 632
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 633
      .jmp 636,   -- 634
      .assign "nt" (.lit 0),   -- 635
      .jmp 637,   -- 636
      .br (.eq (.var "nt") (.sym "NULL" 0)) 640,   -- 637
      .jmp 719,   -- 638
      .jmp 640,   -- 639
      .assign "l" (.var "src"),   -- 640
      .assign "me" .cpu,   -- 641
      .load "self" (Ref.at "current" (.var "me")),   -- 642
      .br .tt 679,   -- 643
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 644
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 648,   -- 645
      .jmp 679,   -- 646
      .jmp 648,   -- 647
      .load "st" (Ref.at "state" (.var "old")),   -- 648
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 652,   -- 649
      .prim "pause",   -- 650
      .jmp 678,   -- 651
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 652
      .prim "preempt_disable",   -- 653
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 654
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 655
      .br (.ne (.var "sv") (.var "tk")) 660,   -- 656
      .prim "pause",   -- 657
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 658
      .jmp 656,   -- 659
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 660
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 661
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 667,   -- 662
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 663
      .prim "preempt_enable",   -- 664
      .jmp 679,   -- 665
      .jmp 678,   -- 666
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 667
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 668
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 669
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 670
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 671
      .load "st2" (Ref.at "state" (.var "self")),   -- 672
      .br (.eq (.var "st2") (.lit 0)) 677,   -- 673
      .prim "pause",   -- 674
      .load "st2" (Ref.at "state" (.var "self")),   -- 675
      .jmp 673,   -- 676
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 677
      .jmp 643,   -- 678
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 0))),   -- 679
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 680
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "f"),   -- 681
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 1))),   -- 682
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 683
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "f"),   -- 684
      .load "e" (Ref.at "umask" (.var "src")),   -- 685
      .store (Ref.at "umask" (.var "nt")) (.var "e"),   -- 686
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 687
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 688
      .br (.eq (.var "lw") (.lit 0)) 692,   -- 689
      .jmp 719,   -- 690
      .jmp 692,   -- 691
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 692
      .prim "preempt_disable",   -- 693
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 694
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 695
      .br (.ne (.var "sv") (.var "tk")) 700,   -- 696
      .prim "pause",   -- 697
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 698
      .jmp 696,   -- 699
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 700
      .br (.eq (.var "cnt") (.lit 0)) 704,   -- 701
      .assign "more" (.lit 0),   -- 702
      .jmp 714,   -- 703
      .choose "t" (.lit 5),   -- 704
      .load "lm" (Ref.at "onts" (.var "t")),   -- 705
      .br (.ne (.var "lm") (.var "l")) 710,   -- 706
      .choose "t" (.lit 5),   -- 707
      .load "lm" (Ref.at "onts" (.var "t")),   -- 708
      .jmp 706,   -- 709
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 710
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 711
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 712
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 713
      .br (.eq (.var "more") (.lit 0)) 717,   -- 714
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 715
      .jmp 717,   -- 716
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 717
      .prim "preempt_enable",   -- 718
      .br (.ne (.var "nt") (.lit 0)) 725,   -- 719
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 720
      .br (.ne (.var "bx") (.lit 0)) 724,   -- 721
      .assign "pt" (.var "nt"),   -- 722
      .jmp 724,   -- 723
      .jmp 725,   -- 724
      .jmp 726,   -- 725
      .jmp 1009,   -- 726
      .br (.eq (.var "op") (.lit 2)) 737,   -- 727
      .br (.ne (.var "tab") (.lit 0)) 736,   -- 728
      .assign "fc" (.var "tab"),   -- 729
      .fetchAdd "_" (Ref.at "refs" (.var "fc")) (.lit 1),   -- 730
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 731
      .br (.ne (.var "bx") (.lit 0)) 735,   -- 732
      .assign "pt" (.var "tab"),   -- 733
      .jmp 735,   -- 734
      .jmp 736,   -- 735
      .jmp 1009,   -- 736
      .br (.eq (.var "op") (.lit 3)) 742,   -- 737
      .br (.eq (.var "tab") (.lit 0)) 741,   -- 738
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 739
      .jmp 741,   -- 740
      .jmp 1009,   -- 741
      .br (.eq (.var "op") (.lit 4)) 748,   -- 742
      .br (.ne (.var "tab") (.lit 0)) 747,   -- 743
      .assign "pt" (.var "tab"),   -- 744
      .assign "tab" (.lit 0),   -- 745
      .jmp 747,   -- 746
      .jmp 1009,   -- 747
      .br (.eq (.var "op") (.lit 5)) 758,   -- 748
      .br (.eq (.var "hv") (.lit 0)) 757,   -- 749
      .choose "mv" (.lit 3),   -- 750
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 751
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 752
      .br (.eq (.var "ok") (.lit 0)) 756,   -- 753
      .assign "hv" (.var "mv"),   -- 754
      .jmp 756,   -- 755
      .jmp 757,   -- 756
      .jmp 1009,   -- 757
      .br (.eq (.var "op") (.lit 6)) 837,   -- 758
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 836,   -- 759
      .assign "fc" (.var "tab"),   -- 760
      .assign "l" (.var "fc"),   -- 761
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
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 800
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 801
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 802
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 803
      .br (.eq (.var "lw") (.lit 0)) 807,   -- 804
      .jmp 834,   -- 805
      .jmp 807,   -- 806
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 807
      .prim "preempt_disable",   -- 808
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 809
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 810
      .br (.ne (.var "sv") (.var "tk")) 815,   -- 811
      .prim "pause",   -- 812
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 813
      .jmp 811,   -- 814
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 815
      .br (.eq (.var "cnt") (.lit 0)) 819,   -- 816
      .assign "more" (.lit 0),   -- 817
      .jmp 829,   -- 818
      .choose "t" (.lit 5),   -- 819
      .load "lm" (Ref.at "onts" (.var "t")),   -- 820
      .br (.ne (.var "lm") (.var "l")) 825,   -- 821
      .choose "t" (.lit 5),   -- 822
      .load "lm" (Ref.at "onts" (.var "t")),   -- 823
      .jmp 821,   -- 824
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 825
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 826
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 827
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 828
      .br (.eq (.var "more") (.lit 0)) 832,   -- 829
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 830
      .jmp 832,   -- 831
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 832
      .prim "preempt_enable",   -- 833
      .assign "hv" (.var "f"),   -- 834
      .jmp 836,   -- 835
      .jmp 1009,   -- 836
      .br (.eq (.var "op") (.lit 7)) 916,   -- 837
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 915,   -- 838
      .assign "fc" (.var "tab"),   -- 839
      .assign "l" (.var "fc"),   -- 840
      .assign "me" .cpu,   -- 841
      .load "self" (Ref.at "current" (.var "me")),   -- 842
      .br .tt 879,   -- 843
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 844
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 848,   -- 845
      .jmp 879,   -- 846
      .jmp 848,   -- 847
      .load "st" (Ref.at "state" (.var "old")),   -- 848
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 852,   -- 849
      .prim "pause",   -- 850
      .jmp 878,   -- 851
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 852
      .prim "preempt_disable",   -- 853
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 854
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 855
      .br (.ne (.var "sv") (.var "tk")) 860,   -- 856
      .prim "pause",   -- 857
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 858
      .jmp 856,   -- 859
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 860
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 861
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 867,   -- 862
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 863
      .prim "preempt_enable",   -- 864
      .jmp 879,   -- 865
      .jmp 878,   -- 866
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 867
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 868
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 869
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 870
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 871
      .load "st2" (Ref.at "state" (.var "self")),   -- 872
      .br (.eq (.var "st2") (.lit 0)) 877,   -- 873
      .prim "pause",   -- 874
      .load "st2" (Ref.at "state" (.var "self")),   -- 875
      .jmp 873,   -- 876
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 877
      .jmp 843,   -- 878
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 879
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 880
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 881
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 882
      .br (.eq (.var "lw") (.lit 0)) 886,   -- 883
      .jmp 913,   -- 884
      .jmp 886,   -- 885
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 886
      .prim "preempt_disable",   -- 887
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 888
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 889
      .br (.ne (.var "sv") (.var "tk")) 894,   -- 890
      .prim "pause",   -- 891
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 892
      .jmp 890,   -- 893
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 894
      .br (.eq (.var "cnt") (.lit 0)) 898,   -- 895
      .assign "more" (.lit 0),   -- 896
      .jmp 908,   -- 897
      .choose "t" (.lit 5),   -- 898
      .load "lm" (Ref.at "onts" (.var "t")),   -- 899
      .br (.ne (.var "lm") (.var "l")) 904,   -- 900
      .choose "t" (.lit 5),   -- 901
      .load "lm" (Ref.at "onts" (.var "t")),   -- 902
      .jmp 900,   -- 903
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 904
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 905
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 906
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 907
      .br (.eq (.var "more") (.lit 0)) 911,   -- 908
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 909
      .jmp 911,   -- 910
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 911
      .prim "preempt_enable",   -- 912
      .assign "hv" (.var "f"),   -- 913
      .jmp 915,   -- 914
      .jmp 1009,   -- 915
      .br (.eq (.var "op") (.lit 8)) 1005,   -- 916
      .br (.and (.ne (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 1004,   -- 917
      .assign "fc" (.var "tab"),   -- 918
      .assign "nv" (.var "hv"),   -- 919
      .assign "l" (.var "fc"),   -- 920
      .assign "me" .cpu,   -- 921
      .load "self" (Ref.at "current" (.var "me")),   -- 922
      .br .tt 959,   -- 923
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 924
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 928,   -- 925
      .jmp 959,   -- 926
      .jmp 928,   -- 927
      .load "st" (Ref.at "state" (.var "old")),   -- 928
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 932,   -- 929
      .prim "pause",   -- 930
      .jmp 958,   -- 931
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 932
      .prim "preempt_disable",   -- 933
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 934
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 935
      .br (.ne (.var "sv") (.var "tk")) 940,   -- 936
      .prim "pause",   -- 937
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 938
      .jmp 936,   -- 939
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 940
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 941
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 947,   -- 942
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 943
      .prim "preempt_enable",   -- 944
      .jmp 959,   -- 945
      .jmp 958,   -- 946
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 947
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 948
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 949
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 950
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 951
      .load "st2" (Ref.at "state" (.var "self")),   -- 952
      .br (.eq (.var "st2") (.lit 0)) 957,   -- 953
      .prim "pause",   -- 954
      .load "st2" (Ref.at "state" (.var "self")),   -- 955
      .jmp 953,   -- 956
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 957
      .jmp 923,   -- 958
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 959
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.var "nv"),   -- 960
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 961
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 962
      .br (.eq (.var "lw") (.lit 0)) 966,   -- 963
      .jmp 993,   -- 964
      .jmp 966,   -- 965
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 966
      .prim "preempt_disable",   -- 967
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 968
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 969
      .br (.ne (.var "sv") (.var "tk")) 974,   -- 970
      .prim "pause",   -- 971
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 972
      .jmp 970,   -- 973
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 974
      .br (.eq (.var "cnt") (.lit 0)) 978,   -- 975
      .assign "more" (.lit 0),   -- 976
      .jmp 988,   -- 977
      .choose "t" (.lit 5),   -- 978
      .load "lm" (Ref.at "onts" (.var "t")),   -- 979
      .br (.ne (.var "lm") (.var "l")) 984,   -- 980
      .choose "t" (.lit 5),   -- 981
      .load "lm" (Ref.at "onts" (.var "t")),   -- 982
      .jmp 980,   -- 983
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 984
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 985
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 986
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 987
      .br (.eq (.var "more") (.lit 0)) 991,   -- 988
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 989
      .jmp 991,   -- 990
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 991
      .prim "preempt_enable",   -- 992
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 993
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 994
      .br (.ne (.var "sn") (.var "ov")) 999,   -- 995
      .assign "ov" (.var "sn"),   -- 996
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 997
      .jmp 995,   -- 998
      .br (.eq (.var "ov") (.lit 1)) 1002,   -- 999
      .prim "vnode_release(f)",   -- 1000
      .jmp 1002,   -- 1001
      .assign "hv" (.lit 0),   -- 1002
      .jmp 1004,   -- 1003
      .jmp 1009,   -- 1004
      .br (.ne (.var "hv") (.lit 0)) 1009,   -- 1005
      .assign "pv" (.var "hv"),   -- 1006
      .assign "hv" (.lit 0),   -- 1007
      .jmp 1009,   -- 1008
      .br (.ne (.var "pt") (.lit 0)) 1045,   -- 1009
      .assign "fc" (.var "pt"),   -- 1010
      .load "ov" (Ref.at "refs" (.var "fc")),   -- 1011
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1012
      .br (.ne (.var "sn") (.var "ov")) 1017,   -- 1013
      .assign "ov" (.var "sn"),   -- 1014
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1015
      .jmp 1013,   -- 1016
      .br (.ne (.var "ov") (.lit 1)) 1020,   -- 1017
      .jmp 1043,   -- 1018
      .jmp 1020,   -- 1019
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 1020
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))) (.sym "NULL" 0),   -- 1021
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 1022
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1023
      .br (.ne (.var "sn") (.var "ov")) 1028,   -- 1024
      .assign "ov" (.var "sn"),   -- 1025
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1026
      .jmp 1024,   -- 1027
      .br (.eq (.var "ov") (.lit 1)) 1031,   -- 1028
      .prim "vnode_release(f)",   -- 1029
      .jmp 1031,   -- 1030
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 1031
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.sym "NULL" 0),   -- 1032
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 1033
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1034
      .br (.ne (.var "sn") (.var "ov")) 1039,   -- 1035
      .assign "ov" (.var "sn"),   -- 1036
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1037
      .jmp 1035,   -- 1038
      .br (.eq (.var "ov") (.lit 1)) 1042,   -- 1039
      .prim "vnode_release(f)",   -- 1040
      .jmp 1042,   -- 1041
      .xchg "_" (Ref.at "clive" (.var "fc")) (.lit 0),   -- 1042
      .assign "pt" (.lit 0),   -- 1043
      .jmp 1045,   -- 1044
      .br (.ne (.var "pv") (.lit 0)) 1058,   -- 1045
      .assign "f" (.var "pv"),   -- 1046
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 1047
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1048
      .br (.ne (.var "sn") (.var "ov")) 1053,   -- 1049
      .assign "ov" (.var "sn"),   -- 1050
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1051
      .jmp 1049,   -- 1052
      .br (.eq (.var "ov") (.lit 1)) 1056,   -- 1053
      .prim "vnode_release(f)",   -- 1054
      .jmp 1056,   -- 1055
      .assign "pv" (.lit 0),   -- 1056
      .jmp 1058,   -- 1057
      .jmp 2   -- 1058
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
theorem sim_chunk9 : (List.range' 900 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk10 : (List.range' 1000 59).all simAt = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by
  rw [progC_eq, progA_eq]
  unfold simOK
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 1059 := by
    have := List.mem_range.1 hp
    have e : progCL.length = 1059 := by decide +kernel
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
  exact List.all_eq_true.1 sim_chunk10 p (hmem 1000 59 (by omega) (by omega))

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
  by_cases h : c.pc ≤ 1 <;> by_cases h' : 603 ≤ c.pc ∧ c.pc ≤ 801 <;> simp [viewF, RMap.proj, h, h']

theorem viewF_proj_id (c : Cpu) : (viewF (rmap.proj c)).id = (viewF c).id := by
  by_cases h : c.pc ≤ 1 <;> by_cases h' : 603 ≤ c.pc ∧ c.pc ≤ 801 <;> simp [viewF, RMap.proj, h, h']

theorem viewF_lo {c : Cpu} (h : c.pc ≤ 1) : viewF c = c := by simp [viewF, h]

theorem viewF_else {c : Cpu} (h : ¬ c.pc ≤ 1) (h' : ¬ (603 ≤ c.pc ∧ c.pc ≤ 801)) :
    viewF c = { pc := 2, id := c.id, l := keepF c.l } := by simp [viewF, h, h']

theorem viewF_proj_l (c : Cpu) (x : String) (hx : rmap.keepL x = true) :
    (viewF (rmap.proj c)).l x = (viewF c).l x := by
  have e : rmap.locals c.l x = c.l x := by simp [RMap.locals, hx]
  by_cases h : c.pc ≤ 1
  · rw [viewF_lo (c := rmap.proj c) h, viewF_lo h]; exact e
  · by_cases h' : 603 ≤ c.pc ∧ c.pc ≤ 801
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
