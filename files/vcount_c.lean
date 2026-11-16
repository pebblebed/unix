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
   630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648,
   649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667,
   668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686,
   687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705,
   706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724,
   725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743,
   744, 745, 746, 748, 748, 748, 748, 748, 748, 743, 744, 744, 744, 744, 744, 744, 744, 744, 745,
   746, 746, 746, 748, 748, 748, 748, 748, 748, 748, 748, 748, 748, 748, 748, 748, 749, 750, 751,
   752, 753, 754, 755, 756, 757, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758,
   758, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758, 758,
   759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777,
   778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796,
   797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 808, 808, 808, 808, 808, 808, 803, 804, 804,
   804, 804, 804, 804, 804, 804, 805, 806, 806, 806, 808, 808, 808, 808, 808, 808, 808, 808, 808,
   808, 808, 808, 808, 809, 810, 811, 812, 812, 812, 812, 812, 812, 812, 812, 812, 812, 812, 812,
   812, 812, 812, 812, 812, 812, 812, 812, 812, 812, 812, 812, 812, 812, 812, 812, 812, 812, 812,
   812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 826, 826, 826, 826, 826, 826,
   821, 822, 822, 822, 822, 822, 822, 822, 822, 823, 824, 824, 824, 826, 826, 826, 826, 826, 826,
   826, 826, 826, 826, 826, 826, 826, 827, 828, 829, 830, 830, 830, 830, 830, 830, 830, 830, 830,
   830, 830, 830, 830, 830, 830, 830, 830, 830, 830, 830, 830, 830, 830, 830, 830, 830, 830, 830,
   830, 830, 830, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 845, 845,
   845, 845, 845, 845, 840, 841, 841, 841, 841, 841, 841, 841, 841, 842, 843, 843, 843, 845, 845,
   845, 845, 845, 845, 845, 845, 845, 845, 845, 845, 845, 846, 847, 848, 849, 849, 849, 849, 849,
   849, 849, 849, 849, 849, 849, 849, 849, 849, 849, 849, 849, 849, 849, 849, 849, 849, 849, 849,
   849, 849, 849, 849, 849, 849, 849, 849, 850, 851, 852, 853, 854, 855, 855, 855, 855, 856, 857,
   858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876,
   877, 878, 879, 880, 881, 881, 881, 881, 882, 883, 884, 885, 886, 887, 888, 889, 889, 889, 889,
   890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 900, 900, 900, 901, 902]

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
                      x == "sk" || x == "c" || x == "nd" || x == "ls" || x == "lk" || x == "nl" ||
                      x == "fol" || x == "lnk" || x == "sq" || x == "stk"
    φ := fun p => phiTable.getD p 903 }

set_option maxRecDepth 16000 in
/-- The program as a literal, so the check reads it rather than
compiling it at every instruction. -/
def progCL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 1159,   -- 2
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
      .jmp 1158,   -- 702
      .choose "op" (.lit 10),   -- 703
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
      .jmp 1109,   -- 725
      .br (.eq (.var "op") (.lit 1)) 827,   -- 726
      .br (.ne (.var "tab") (.lit 0)) 826,   -- 727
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
      .jmp 819,   -- 738
      .jmp 740,   -- 739
      .assign "l" (.var "src"),   -- 740
      .assign "me" .cpu,   -- 741
      .load "self" (Ref.at "current" (.var "me")),   -- 742
      .br .tt 779,   -- 743
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 744
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 748,   -- 745
      .jmp 779,   -- 746
      .jmp 748,   -- 747
      .load "st" (Ref.at "state" (.var "old")),   -- 748
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 752,   -- 749
      .prim "pause",   -- 750
      .jmp 778,   -- 751
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 752
      .prim "preempt_disable",   -- 753
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 754
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 755
      .br (.ne (.var "sv") (.var "tk")) 760,   -- 756
      .prim "pause",   -- 757
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 758
      .jmp 756,   -- 759
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 760
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 761
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 767,   -- 762
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 763
      .prim "preempt_enable",   -- 764
      .jmp 779,   -- 765
      .jmp 778,   -- 766
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 767
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 768
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 769
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 770
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 771
      .load "st2" (Ref.at "state" (.var "self")),   -- 772
      .br (.eq (.var "st2") (.lit 0)) 777,   -- 773
      .prim "pause",   -- 774
      .load "st2" (Ref.at "state" (.var "self")),   -- 775
      .jmp 773,   -- 776
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 777
      .jmp 743,   -- 778
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 0))),   -- 779
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 780
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 0))) (.var "f"),   -- 781
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.lit 2)) (.lit 1))),   -- 782
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 783
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.lit 2)) (.lit 1))) (.var "f"),   -- 784
      .load "e" (Ref.at "umask" (.var "src")),   -- 785
      .store (Ref.at "umask" (.var "nt")) (.var "e"),   -- 786
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 787
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 788
      .br (.eq (.var "lw") (.lit 0)) 792,   -- 789
      .jmp 819,   -- 790
      .jmp 792,   -- 791
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 792
      .prim "preempt_disable",   -- 793
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 794
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 795
      .br (.ne (.var "sv") (.var "tk")) 800,   -- 796
      .prim "pause",   -- 797
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 798
      .jmp 796,   -- 799
      .choose "more" (.lit 2),   -- 800
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 801
      .br (.eq (.var "cnt") (.lit 0)) 804,   -- 802
      .jmp 814,   -- 803
      .choose "t" (.lit 9),   -- 804
      .load "lm" (Ref.at "onts" (.var "t")),   -- 805
      .br (.ne (.var "lm") (.var "l")) 810,   -- 806
      .choose "t" (.lit 9),   -- 807
      .load "lm" (Ref.at "onts" (.var "t")),   -- 808
      .jmp 806,   -- 809
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 810
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 811
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 812
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 813
      .br (.eq (.var "more") (.lit 0)) 817,   -- 814
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 815
      .jmp 817,   -- 816
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 817
      .prim "preempt_enable",   -- 818
      .br (.ne (.var "nt") (.lit 0)) 825,   -- 819
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 820
      .br (.ne (.var "bx") (.lit 0)) 824,   -- 821
      .assign "pt" (.var "nt"),   -- 822
      .jmp 824,   -- 823
      .jmp 825,   -- 824
      .jmp 826,   -- 825
      .jmp 1109,   -- 826
      .br (.eq (.var "op") (.lit 2)) 837,   -- 827
      .br (.ne (.var "tab") (.lit 0)) 836,   -- 828
      .assign "fc" (.var "tab"),   -- 829
      .fetchAdd "_" (Ref.at "refs" (.var "fc")) (.lit 1),   -- 830
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 831
      .br (.ne (.var "bx") (.lit 0)) 835,   -- 832
      .assign "pt" (.var "tab"),   -- 833
      .jmp 835,   -- 834
      .jmp 836,   -- 835
      .jmp 1109,   -- 836
      .br (.eq (.var "op") (.lit 3)) 842,   -- 837
      .br (.eq (.var "tab") (.lit 0)) 841,   -- 838
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 839
      .jmp 841,   -- 840
      .jmp 1109,   -- 841
      .br (.eq (.var "op") (.lit 4)) 848,   -- 842
      .br (.ne (.var "tab") (.lit 0)) 847,   -- 843
      .assign "pt" (.var "tab"),   -- 844
      .assign "tab" (.lit 0),   -- 845
      .jmp 847,   -- 846
      .jmp 1109,   -- 847
      .br (.eq (.var "op") (.lit 5)) 858,   -- 848
      .br (.eq (.var "hv") (.lit 0)) 857,   -- 849
      .choose "mv" (.lit 3),   -- 850
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 851
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 852
      .br (.eq (.var "ok") (.lit 0)) 856,   -- 853
      .assign "hv" (.var "mv"),   -- 854
      .jmp 856,   -- 855
      .jmp 857,   -- 856
      .jmp 1109,   -- 857
      .br (.eq (.var "op") (.lit 6)) 937,   -- 858
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 936,   -- 859
      .assign "fc" (.var "tab"),   -- 860
      .assign "l" (.var "fc"),   -- 861
      .assign "me" .cpu,   -- 862
      .load "self" (Ref.at "current" (.var "me")),   -- 863
      .br .tt 900,   -- 864
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 865
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 869,   -- 866
      .jmp 900,   -- 867
      .jmp 869,   -- 868
      .load "st" (Ref.at "state" (.var "old")),   -- 869
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 873,   -- 870
      .prim "pause",   -- 871
      .jmp 899,   -- 872
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 873
      .prim "preempt_disable",   -- 874
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 875
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 876
      .br (.ne (.var "sv") (.var "tk")) 881,   -- 877
      .prim "pause",   -- 878
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 879
      .jmp 877,   -- 880
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 881
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 882
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 888,   -- 883
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 884
      .prim "preempt_enable",   -- 885
      .jmp 900,   -- 886
      .jmp 899,   -- 887
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 888
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 889
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 890
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 891
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 892
      .load "st2" (Ref.at "state" (.var "self")),   -- 893
      .br (.eq (.var "st2") (.lit 0)) 898,   -- 894
      .prim "pause",   -- 895
      .load "st2" (Ref.at "state" (.var "self")),   -- 896
      .jmp 894,   -- 897
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 898
      .jmp 864,   -- 899
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 900
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 901
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 902
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 903
      .br (.eq (.var "lw") (.lit 0)) 907,   -- 904
      .jmp 934,   -- 905
      .jmp 907,   -- 906
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 907
      .prim "preempt_disable",   -- 908
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 909
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 910
      .br (.ne (.var "sv") (.var "tk")) 915,   -- 911
      .prim "pause",   -- 912
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 913
      .jmp 911,   -- 914
      .choose "more" (.lit 2),   -- 915
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 916
      .br (.eq (.var "cnt") (.lit 0)) 919,   -- 917
      .jmp 929,   -- 918
      .choose "t" (.lit 9),   -- 919
      .load "lm" (Ref.at "onts" (.var "t")),   -- 920
      .br (.ne (.var "lm") (.var "l")) 925,   -- 921
      .choose "t" (.lit 9),   -- 922
      .load "lm" (Ref.at "onts" (.var "t")),   -- 923
      .jmp 921,   -- 924
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 925
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 926
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 927
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 928
      .br (.eq (.var "more") (.lit 0)) 932,   -- 929
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 930
      .jmp 932,   -- 931
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 932
      .prim "preempt_enable",   -- 933
      .assign "hv" (.var "f"),   -- 934
      .jmp 936,   -- 935
      .jmp 1109,   -- 936
      .br (.eq (.var "op") (.lit 7)) 1016,   -- 937
      .br (.and (.ne (.var "tab") (.lit 0)) (.eq (.var "hv") (.lit 0))) 1015,   -- 938
      .assign "fc" (.var "tab"),   -- 939
      .assign "l" (.var "fc"),   -- 940
      .assign "me" .cpu,   -- 941
      .load "self" (Ref.at "current" (.var "me")),   -- 942
      .br .tt 979,   -- 943
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 944
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 948,   -- 945
      .jmp 979,   -- 946
      .jmp 948,   -- 947
      .load "st" (Ref.at "state" (.var "old")),   -- 948
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 952,   -- 949
      .prim "pause",   -- 950
      .jmp 978,   -- 951
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 952
      .prim "preempt_disable",   -- 953
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 954
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 955
      .br (.ne (.var "sv") (.var "tk")) 960,   -- 956
      .prim "pause",   -- 957
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 958
      .jmp 956,   -- 959
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 960
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 961
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 967,   -- 962
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 963
      .prim "preempt_enable",   -- 964
      .jmp 979,   -- 965
      .jmp 978,   -- 966
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 967
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 968
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 969
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 970
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 971
      .load "st2" (Ref.at "state" (.var "self")),   -- 972
      .br (.eq (.var "st2") (.lit 0)) 977,   -- 973
      .prim "pause",   -- 974
      .load "st2" (Ref.at "state" (.var "self")),   -- 975
      .jmp 973,   -- 976
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 977
      .jmp 943,   -- 978
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 979
      .fetchAdd "_" (Ref.at "vcnt" (.var "f")) (.lit 1),   -- 980
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 981
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 982
      .br (.eq (.var "lw") (.lit 0)) 986,   -- 983
      .jmp 1013,   -- 984
      .jmp 986,   -- 985
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 986
      .prim "preempt_disable",   -- 987
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 988
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 989
      .br (.ne (.var "sv") (.var "tk")) 994,   -- 990
      .prim "pause",   -- 991
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 992
      .jmp 990,   -- 993
      .choose "more" (.lit 2),   -- 994
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 995
      .br (.eq (.var "cnt") (.lit 0)) 998,   -- 996
      .jmp 1008,   -- 997
      .choose "t" (.lit 9),   -- 998
      .load "lm" (Ref.at "onts" (.var "t")),   -- 999
      .br (.ne (.var "lm") (.var "l")) 1004,   -- 1000
      .choose "t" (.lit 9),   -- 1001
      .load "lm" (Ref.at "onts" (.var "t")),   -- 1002
      .jmp 1000,   -- 1003
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1004
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1005
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1006
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1007
      .br (.eq (.var "more") (.lit 0)) 1011,   -- 1008
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1009
      .jmp 1011,   -- 1010
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1011
      .prim "preempt_enable",   -- 1012
      .assign "hv" (.var "f"),   -- 1013
      .jmp 1015,   -- 1014
      .jmp 1109,   -- 1015
      .br (.eq (.var "op") (.lit 8)) 1105,   -- 1016
      .br (.and (.ne (.var "tab") (.lit 0)) (.ne (.var "hv") (.lit 0))) 1104,   -- 1017
      .assign "fc" (.var "tab"),   -- 1018
      .assign "nv" (.var "hv"),   -- 1019
      .assign "l" (.var "fc"),   -- 1020
      .assign "me" .cpu,   -- 1021
      .load "self" (Ref.at "current" (.var "me")),   -- 1022
      .br .tt 1059,   -- 1023
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1024
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1028,   -- 1025
      .jmp 1059,   -- 1026
      .jmp 1028,   -- 1027
      .load "st" (Ref.at "state" (.var "old")),   -- 1028
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1032,   -- 1029
      .prim "pause",   -- 1030
      .jmp 1058,   -- 1031
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1032
      .prim "preempt_disable",   -- 1033
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1034
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1035
      .br (.ne (.var "sv") (.var "tk")) 1040,   -- 1036
      .prim "pause",   -- 1037
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1038
      .jmp 1036,   -- 1039
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1040
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1041
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1047,   -- 1042
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1043
      .prim "preempt_enable",   -- 1044
      .jmp 1059,   -- 1045
      .jmp 1058,   -- 1046
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1047
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1048
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1049
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1050
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1051
      .load "st2" (Ref.at "state" (.var "self")),   -- 1052
      .br (.eq (.var "st2") (.lit 0)) 1057,   -- 1053
      .prim "pause",   -- 1054
      .load "st2" (Ref.at "state" (.var "self")),   -- 1055
      .jmp 1053,   -- 1056
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1057
      .jmp 1023,   -- 1058
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 1059
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.var "nv"),   -- 1060
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1061
      .load "lw" (Ref.at "waiters" (.var "l")),   -- 1062
      .br (.eq (.var "lw") (.lit 0)) 1066,   -- 1063
      .jmp 1093,   -- 1064
      .jmp 1066,   -- 1065
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1066
      .prim "preempt_disable",   -- 1067
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1068
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1069
      .br (.ne (.var "sv") (.var "tk")) 1074,   -- 1070
      .prim "pause",   -- 1071
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1072
      .jmp 1070,   -- 1073
      .choose "more" (.lit 2),   -- 1074
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1075
      .br (.eq (.var "cnt") (.lit 0)) 1078,   -- 1076
      .jmp 1088,   -- 1077
      .choose "t" (.lit 9),   -- 1078
      .load "lm" (Ref.at "onts" (.var "t")),   -- 1079
      .br (.ne (.var "lm") (.var "l")) 1084,   -- 1080
      .choose "t" (.lit 9),   -- 1081
      .load "lm" (Ref.at "onts" (.var "t")),   -- 1082
      .jmp 1080,   -- 1083
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1084
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1085
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1086
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1087
      .br (.eq (.var "more") (.lit 0)) 1091,   -- 1088
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1089
      .jmp 1091,   -- 1090
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1091
      .prim "preempt_enable",   -- 1092
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 1093
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1094
      .br (.ne (.var "sn") (.var "ov")) 1099,   -- 1095
      .assign "ov" (.var "sn"),   -- 1096
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1097
      .jmp 1095,   -- 1098
      .br (.eq (.var "ov") (.lit 1)) 1102,   -- 1099
      .prim "vnode_release(f)",   -- 1100
      .jmp 1102,   -- 1101
      .assign "hv" (.lit 0),   -- 1102
      .jmp 1104,   -- 1103
      .jmp 1109,   -- 1104
      .br (.ne (.var "hv") (.lit 0)) 1109,   -- 1105
      .assign "pv" (.var "hv"),   -- 1106
      .assign "hv" (.lit 0),   -- 1107
      .jmp 1109,   -- 1108
      .br (.ne (.var "pt") (.lit 0)) 1145,   -- 1109
      .assign "fc" (.var "pt"),   -- 1110
      .load "ov" (Ref.at "refs" (.var "fc")),   -- 1111
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1112
      .br (.ne (.var "sn") (.var "ov")) 1117,   -- 1113
      .assign "ov" (.var "sn"),   -- 1114
      .cas "sn" (Ref.at "refs" (.var "fc")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1115
      .jmp 1113,   -- 1116
      .br (.ne (.var "ov") (.lit 1)) 1120,   -- 1117
      .jmp 1143,   -- 1118
      .jmp 1120,   -- 1119
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))),   -- 1120
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 0))) (.sym "NULL" 0),   -- 1121
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 1122
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1123
      .br (.ne (.var "sn") (.var "ov")) 1128,   -- 1124
      .assign "ov" (.var "sn"),   -- 1125
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1126
      .jmp 1124,   -- 1127
      .br (.eq (.var "ov") (.lit 1)) 1131,   -- 1128
      .prim "vnode_release(f)",   -- 1129
      .jmp 1131,   -- 1130
      .load "f" (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))),   -- 1131
      .store (Ref.at "slot" (.add (.mul (.var "fc") (.lit 2)) (.lit 1))) (.sym "NULL" 0),   -- 1132
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 1133
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1134
      .br (.ne (.var "sn") (.var "ov")) 1139,   -- 1135
      .assign "ov" (.var "sn"),   -- 1136
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1137
      .jmp 1135,   -- 1138
      .br (.eq (.var "ov") (.lit 1)) 1142,   -- 1139
      .prim "vnode_release(f)",   -- 1140
      .jmp 1142,   -- 1141
      .xchg "_" (Ref.at "clive" (.var "fc")) (.lit 0),   -- 1142
      .assign "pt" (.lit 0),   -- 1143
      .jmp 1145,   -- 1144
      .br (.ne (.var "pv") (.lit 0)) 1158,   -- 1145
      .assign "f" (.var "pv"),   -- 1146
      .load "ov" (Ref.at "vcnt" (.var "f")),   -- 1147
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1148
      .br (.ne (.var "sn") (.var "ov")) 1153,   -- 1149
      .assign "ov" (.var "sn"),   -- 1150
      .cas "sn" (Ref.at "vcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1151
      .jmp 1149,   -- 1152
      .br (.eq (.var "ov") (.lit 1)) 1156,   -- 1153
      .prim "vnode_release(f)",   -- 1154
      .jmp 1156,   -- 1155
      .assign "pv" (.lit 0),   -- 1156
      .jmp 1158,   -- 1157
      .jmp 2   -- 1158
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
theorem sim_chunk10 : (List.range' 1000 100).all simAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk11 : (List.range' 1100 59).all simAt = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by
  rw [progC_eq, progA_eq]
  unfold simOK
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 1159 := by
    have := List.mem_range.1 hp
    have e : progCL.length = 1159 := by decide +kernel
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
  exact List.all_eq_true.1 sim_chunk11 p (hmem 1100 59 (by omega) (by omega))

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
  by_cases h : c.pc ≤ 1 <;> by_cases h' : 703 ≤ c.pc ∧ c.pc ≤ 901 <;> simp [viewF, RMap.proj, h, h']

theorem viewF_proj_id (c : Cpu) : (viewF (rmap.proj c)).id = (viewF c).id := by
  by_cases h : c.pc ≤ 1 <;> by_cases h' : 703 ≤ c.pc ∧ c.pc ≤ 901 <;> simp [viewF, RMap.proj, h, h']

theorem viewF_lo {c : Cpu} (h : c.pc ≤ 1) : viewF c = c := by simp [viewF, h]

theorem viewF_else {c : Cpu} (h : ¬ c.pc ≤ 1) (h' : ¬ (703 ≤ c.pc ∧ c.pc ≤ 901)) :
    viewF c = { pc := 2, id := c.id, l := keepF c.l } := by simp [viewF, h, h']

theorem viewF_proj_l (c : Cpu) (x : String) (hx : rmap.keepL x = true) :
    (viewF (rmap.proj c)).l x = (viewF c).l x := by
  have e : rmap.locals c.l x = c.l x := by simp [RMap.locals, hx]
  by_cases h : c.pc ≤ 1
  · rw [viewF_lo (c := rmap.proj c) h, viewF_lo h]; exact e
  · by_cases h' : 703 ≤ c.pc ∧ c.pc ≤ 901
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
     viewV_proj_l c "lnk" (by simp [rmap]),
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
     viewV_proj_l c "sq" (by simp [rmap]),
     viewV_proj_l c "start" (by simp [rmap]),
     viewV_proj_l c "stk" (by simp [rmap]),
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
