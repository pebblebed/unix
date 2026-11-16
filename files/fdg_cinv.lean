-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_vinv
import model.Trie

/-!
# files/fdg_cinv.lean

The growing table's program with the adaptive lock's real bodies
inlined (`progC`, 3211 instructions: the text files/fd.c is to be
emitted from) against the same program over the lock's
specification (`progP`), by model/Refine.lean, as files/fd_inv.lean
does for the table that does not grow: the pc map computed from the
one statement (`phiOf`), the check that every concrete instruction
stutters or matches (`sim_ok`, in chunks of a hundred pcs), and
`refines`: every state the concrete program reaches is, through the
map, a state `progP` reaches. With files/fdg_vinv.lean's `sim` that
state stands beside one of the logical program, which has the
invariant (`c_view`); read off it, of the concrete program:
`c_storage_out`, `c_storage_one_table`, `c_sized`,
`c_reserved_empty`.
-/

set_option warningAsError true

namespace Files.Fdg
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

/-! ## The concrete program

The pc map is computed from the program's one statement: the two
programs are `test true` over the real and the abstract bodies,
walked together; an acquire's or a release's real body maps by the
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
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
   50, 50, 50, 50, 50, 50, 45, 46, 46, 46, 46, 46, 46, 46, 46, 47, 48, 48, 48, 50, 50, 50, 50,
   50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
   65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87,
   88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108,
   109, 110, 111, 112, 113, 114, 115, 116, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117,
   117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117,
   117, 117, 117, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131,
   132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132,
   132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 133, 134, 135, 136,
   137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154,
   155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172,
   173, 174, 175, 176, 177, 178, 179, 181, 181, 181, 181, 181, 181, 176, 177, 177, 177, 177,
   177, 177, 177, 177, 178, 179, 179, 179, 181, 181, 181, 181, 181, 181, 181, 181, 181, 181,
   181, 181, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 193, 193, 193,
   193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193,
   193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 194, 195, 196, 197, 198, 199, 200, 201,
   202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219,
   220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 232, 232, 232, 232, 232,
   232, 232, 232, 232, 232, 232, 232, 232, 232, 232, 232, 232, 232, 232, 232, 232, 232, 232,
   232, 232, 232, 232, 232, 232, 232, 232, 233, 234, 235, 236, 237, 238, 239, 239, 239, 239,
   239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239,
   239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 240, 241, 242, 243, 244, 245, 246, 247,
   248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 261, 261, 261, 261, 261, 261,
   256, 257, 257, 257, 257, 257, 257, 257, 257, 258, 259, 259, 259, 261, 261, 261, 261, 261,
   261, 261, 261, 261, 261, 261, 261, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271,
   271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271,
   271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 272, 273, 274, 275, 276,
   277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 289, 289, 289, 289, 289, 289, 284,
   285, 285, 285, 285, 285, 285, 285, 285, 286, 287, 287, 287, 289, 289, 289, 289, 289, 289,
   289, 289, 289, 289, 289, 289, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 299,
   299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299,
   299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 300, 301, 302, 303, 304, 305,
   306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323,
   324, 325, 327, 327, 327, 327, 327, 327, 322, 323, 323, 323, 323, 323, 323, 323, 323, 324,
   325, 325, 325, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 328, 329,
   330, 331, 332, 333, 334, 335, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336,
   336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336,
   336, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352,
   353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370,
   371, 372, 373, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374,
   374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374, 375,
   376, 377, 378, 379, 380, 381, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382,
   382, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382,
   382, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 393, 393, 393, 393, 393,
   393, 393, 393, 393, 393, 393, 393, 393, 393, 393, 393, 393, 393, 393, 393, 393, 393, 393,
   393, 393, 393, 393, 393, 393, 393, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403,
   404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 419, 419, 419, 419,
   419, 419, 414, 415, 415, 415, 415, 415, 415, 415, 415, 416, 417, 417, 417, 419, 419, 419,
   419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 420, 421, 422, 423, 424, 425, 426, 427,
   428, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429,
   429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 429, 430, 431, 432,
   433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 447, 447, 447, 447, 447,
   447, 442, 443, 443, 443, 443, 443, 443, 443, 443, 444, 445, 445, 445, 447, 447, 447, 447,
   447, 447, 447, 447, 447, 447, 447, 447, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456,
   457, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458,
   458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 459, 460, 461,
   462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 476, 476, 476, 476, 476,
   476, 471, 472, 472, 472, 472, 472, 472, 472, 472, 473, 474, 474, 474, 476, 476, 476, 476,
   476, 476, 476, 476, 476, 476, 476, 476, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485,
   486, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487,
   487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 488, 489, 490,
   491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508,
   509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526,
   526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 526,
   526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 526, 527, 528, 529, 530, 531,
   532, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533,
   533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 534, 535, 536,
   537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 550, 550, 550, 550, 550, 550,
   545, 546, 546, 546, 546, 546, 546, 546, 546, 547, 548, 548, 548, 550, 550, 550, 550, 550,
   550, 550, 550, 550, 550, 550, 550, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560,
   561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 561,
   561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 561, 562, 563, 564, 565,
   566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583,
   584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 600,
   600, 600, 600, 600, 600, 600, 600, 600, 600, 600, 600, 600, 600, 600, 600, 600, 600, 600,
   600, 600, 600, 600, 600, 600, 600, 600, 600, 600, 600, 600, 601, 602, 603, 604, 605, 606,
   607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607,
   607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 608, 609, 610, 611,
   612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629,
   630, 631, 633, 633, 633, 633, 633, 633, 628, 629, 629, 629, 629, 629, 629, 629, 629, 630,
   631, 631, 631, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 634, 635,
   636, 637, 638, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639,
   639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 640,
   641, 642, 643, 644, 645, 646, 648, 648, 648, 648, 648, 648, 643, 644, 644, 644, 644, 644,
   644, 644, 644, 645, 646, 646, 646, 648, 648, 648, 648, 648, 648, 648, 648, 648, 648, 648,
   648, 648, 649, 650, 651, 652, 652, 652, 652, 652, 652, 652, 652, 652, 652, 652, 652, 652,
   652, 652, 652, 652, 652, 652, 652, 652, 652, 652, 652, 652, 652, 652, 652, 652, 652, 652,
   652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 670,
   670, 670, 670, 670, 670, 665, 666, 666, 666, 666, 666, 666, 666, 666, 667, 668, 668, 668,
   670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 671, 672, 673, 674, 675,
   676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 688, 688, 688, 688, 688,
   688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688,
   688, 688, 688, 688, 688, 688, 688, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698,
   699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716,
   717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734,
   735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752,
   753, 754, 755, 756, 757, 758, 759, 761, 761, 761, 761, 761, 761, 756, 757, 757, 757, 757,
   757, 757, 757, 757, 758, 759, 759, 759, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761,
   761, 761, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 771, 771, 771, 771, 771,
   771, 771, 771, 771, 771, 771, 771, 771, 771, 771, 771, 771, 771, 771, 771, 771, 771, 771,
   771, 771, 771, 771, 771, 771, 771, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781,
   782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 795, 795, 795, 795, 795, 795,
   790, 791, 791, 791, 791, 791, 791, 791, 791, 792, 793, 793, 793, 795, 795, 795, 795, 795,
   795, 795, 795, 795, 795, 795, 795, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805,
   806, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807,
   807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 808, 809, 810,
   811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828,
   829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846,
   846, 846, 846, 846, 846, 846, 846, 846, 846, 846, 846, 846, 846, 846, 846, 846, 846, 846,
   846, 846, 846, 846, 846, 846, 846, 846, 846, 846, 846, 846, 846, 847, 848, 849, 850, 851,
   852, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853,
   853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 853, 854, 855, 856,
   857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 875,
   875, 875, 875, 875, 875, 870, 871, 871, 871, 871, 871, 871, 871, 871, 872, 873, 873, 873,
   875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 876, 877, 878, 879, 880,
   881, 882, 883, 884, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885,
   885, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885, 885,
   886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 898, 898, 898, 898, 898, 898, 893,
   894, 894, 894, 894, 894, 894, 894, 894, 895, 896, 896, 896, 898, 898, 898, 898, 898, 898,
   898, 898, 898, 898, 898, 898, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909,
   909, 909, 909, 909, 909, 909, 909, 909, 909, 909, 909, 909, 909, 909, 909, 909, 909, 909,
   909, 909, 909, 909, 909, 909, 909, 909, 909, 909, 909, 909, 909, 910, 911, 912, 913, 914,
   915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932,
   933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950,
   951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 964, 964, 964, 964, 964, 964,
   959, 960, 960, 960, 960, 960, 960, 960, 960, 961, 962, 962, 962, 964, 964, 964, 964, 964,
   964, 964, 964, 964, 964, 964, 964, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974,
   975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975,
   975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 975, 976, 977, 978, 979,
   980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997,
   998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013,
   1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014,
   1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014, 1014,
   1014, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1021, 1021, 1021, 1021, 1021, 1021,
   1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021,
   1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021, 1021, 1022, 1023, 1024, 1025, 1026,
   1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1036, 1036, 1036, 1036, 1036, 1036, 1031,
   1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1033, 1034, 1034, 1034, 1036, 1036, 1036,
   1036, 1036, 1036, 1036, 1036, 1036, 1036, 1036, 1036, 1036, 1037, 1038, 1039, 1040, 1041,
   1042, 1043, 1044, 1045, 1046, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047,
   1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047,
   1047, 1047, 1047, 1047, 1047, 1047, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055,
   1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070,
   1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085,
   1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086,
   1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086, 1086,
   1086, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1093, 1093, 1093, 1093, 1093, 1093,
   1093, 1093, 1093, 1093, 1093, 1093, 1093, 1093, 1093, 1093, 1093, 1093, 1093, 1093, 1093,
   1093, 1093, 1093, 1093, 1093, 1093, 1093, 1093, 1093, 1093, 1094, 1095, 1096, 1097, 1098,
   1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1113, 1113,
   1113, 1113, 1113, 1113, 1108, 1109, 1109, 1109, 1109, 1109, 1109, 1109, 1109, 1110, 1111,
   1111, 1111, 1113, 1113, 1113, 1113, 1113, 1113, 1113, 1113, 1113, 1113, 1113, 1113, 1113,
   1114, 1115, 1116, 1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117,
   1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117, 1117,
   1117, 1117, 1117, 1117, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127,
   1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142,
   1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157,
   1158, 1159, 1160, 1162, 1162, 1162, 1162, 1162, 1162, 1157, 1158, 1158, 1158, 1158, 1158,
   1158, 1158, 1158, 1159, 1160, 1160, 1160, 1162, 1162, 1162, 1162, 1162, 1162, 1162, 1162,
   1162, 1162, 1162, 1162, 1162, 1163, 1164, 1165, 1166, 1166, 1166, 1166, 1166, 1166, 1166,
   1166, 1166, 1166, 1166, 1166, 1166, 1166, 1166, 1166, 1166, 1166, 1166, 1166, 1166, 1166,
   1166, 1166, 1166, 1166, 1166, 1166, 1166, 1166, 1166, 1166, 1167, 1168, 1169, 1170, 1171,
   1172, 1173, 1175, 1175, 1175, 1175, 1175, 1175, 1170, 1171, 1171, 1171, 1171, 1171, 1171,
   1171, 1171, 1172, 1173, 1173, 1173, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175,
   1175, 1175, 1175, 1175, 1176, 1177, 1178, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179,
   1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179,
   1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1180, 1181, 1182, 1183, 1184, 1185,
   1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1200,
   1201, 1202, 1203, 1204, 1205, 1206, 1207, 1209, 1209, 1209, 1209, 1209, 1209, 1204, 1205,
   1205, 1205, 1205, 1205, 1205, 1205, 1205, 1206, 1207, 1207, 1207, 1209, 1209, 1209, 1209,
   1209, 1209, 1209, 1209, 1209, 1209, 1209, 1209, 1209, 1210, 1211, 1212, 1213, 1214, 1215,
   1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215,
   1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215,
   1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1226, 1226, 1226, 1226, 1226,
   1226, 1221, 1222, 1222, 1222, 1222, 1222, 1222, 1222, 1222, 1223, 1224, 1224, 1224, 1226,
   1226, 1226, 1226, 1226, 1226, 1226, 1226, 1226, 1226, 1226, 1226, 1226, 1227, 1228, 1229,
   1230, 1231, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232,
   1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232, 1232,
   1232, 1232, 1232, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242, 1243,
   1245, 1245, 1245, 1245, 1245, 1245, 1240, 1241, 1241, 1241, 1241, 1241, 1241, 1241, 1241,
   1242, 1243, 1243, 1243, 1245, 1245, 1245, 1245, 1245, 1245, 1245, 1245, 1245, 1245, 1245,
   1245, 1245, 1246, 1247, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248,
   1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248,
   1248, 1248, 1248, 1248, 1248, 1248, 1249, 1250]

#guard phiOf (test true acquire release) (test true absAcquire absRelease) 0 == phiTable

/-- The words and locals the abstract program has: the client's, and
the lock's interface (`owner`, `current`, `me`, `self`, `old`). -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pslot" || w == "pclx" || w == "prsv" ||
                      w == "refs" || w == "fcnt" || w == "tlive" || w == "box" || w == "stor" ||
                      w == "cap" || w == "slive"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" ||
                      x == "tab" || x == "nt" || x == "ok" || x == "src" || x == "i" || x == "f" ||
                      x == "e" || x == "bx" || x == "pt" || x == "fdt" || x == "nf" ||
                      x == "cloexec" || x == "minfd" || x == "r" || x == "s" || x == "fd" ||
                      x == "oldfd" || x == "newfd" || x == "of" || x == "on" || x == "pf" ||
                      x == "ov" || x == "sn" || x == "rv" || x == "ra" || x == "rb" || x == "two" ||
                      x == "go" || x == "hf" || x == "cmd" || x == "rf" || x == "fa" || x == "fb" ||
                      x == "pr" || x == "fl" || x == "kT" || x == "kA" || x == "kB" || x == "kRd" ||
                      x == "kWr" || x == "sl" || x == "n" || x == "ns" || x == "os" || x == "gr" ||
                      x == "j" || x == "gf" || x == "ge" || x == "gv" || x == "nsl" || x == "sk"
    φ := fun p => phiTable.getD p 1251 }

/-- `phiTable` as a trie (model/Trie.lean), so the kernel reads the pc
map in a dozen steps. Printed by `#eval IO.println (Tr.ofList
phiTable.toArray).src`; `phiT_ok` is the check that it is the table. -/
def phiT : Tr Nat :=
  (.node (some 0) (.node (some 1) (.node (some 3) (.node (some 7) (.node (some 15) (.node (some
  31) (.node (some 46) (.node (some 97) (.node (some 163) (.node (some 266) (.node (some 447)
  (.node (some 852) .nil .nil) (.node (some 1222) .nil .nil)) (.node (some 639) (.node (some 1047)
  .nil .nil) .nil)) (.node (some 369) (.node (some 543) (.node (some 955) .nil .nil) .nil) (.node
  (some 749) (.node (some 1160) .nil .nil) .nil))) (.node (some 230) (.node (some 302) (.node
  (some 487) (.node (some 888) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 666) (.node
  (some 1093) .nil .nil) .nil)) (.node (some 404) (.node (some 600) (.node (some 1014) .nil .nil)
  .nil) (.node (some 795) (.node (some 1179) .nil .nil) .nil)))) (.node (some 130) (.node (some
  193) (.node (some 285) (.node (some 474) (.node (some 871) .nil .nil) (.node (some 1236) .nil
  .nil)) (.node (some 649) (.node (some 1086) .nil .nil) .nil)) (.node (some 382) (.node (some
  561) (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node (some 1166) .nil .nil) .nil)))
  (.node (some 239) (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node
  (some 688) (.node (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 612) (.node (some
  1024) .nil .nil) .nil) (.node (some 819) (.node (some 1209) .nil .nil) .nil))))) (.node (some
  65) (.node (some 117) (.node (some 178) (.node (some 271) (.node (some 458) (.node (some 853)
  .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 648) (.node (some 1059) .nil .nil) .nil))
  (.node (some 374) (.node (some 550) (.node (some 964) .nil .nil) .nil) (.node (some 761) (.node
  (some 1162) .nil .nil) .nil))) (.node (some 232) (.node (some 323) (.node (some 509) (.node
  (some 898) .nil .nil) .nil) (.node (some 684) (.node (some 1109) .nil .nil) .nil)) (.node (some
  417) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1198)
  .nil .nil) .nil)))) (.node (some 132) (.node (some 198) (.node (some 299) (.node (some 476)
  (.node (some 885) .nil .nil) (.node (some 1245) .nil .nil)) (.node (some 652) (.node (some 1092)
  .nil .nil) .nil)) (.node (some 393) (.node (some 578) (.node (some 990) .nil .nil) .nil) (.node
  (some 784) (.node (some 1175) .nil .nil) .nil))) (.node (some 261) (.node (some 337) (.node
  (some 533) (.node (some 923) .nil .nil) .nil) (.node (some 717) (.node (some 1128) .nil .nil)
  .nil)) (.node (some 439) (.node (some 629) (.node (some 1036) .nil .nil) .nil) (.node (some 846)
  (.node (some 1215) .nil .nil) .nil)))))) (.node (some 47) (.node (some 50) (.node (some 113)
  (.node (some 179) (.node (some 271) (.node (some 457) (.node (some 853) .nil .nil) (.node (some
  1226) .nil .nil)) (.node (some 639) (.node (some 1047) .nil .nil) .nil)) (.node (some 374)
  (.node (some 546) (.node (some 960) .nil .nil) .nil) (.node (some 761) (.node (some 1159) .nil
  .nil) .nil))) (.node (some 232) (.node (some 318) (.node (some 493) (.node (some 894) .nil .nil)
  .nil) (.node (some 670) (.node (some 1109) .nil .nil) .nil)) (.node (some 419) (.node (some 600)
  (.node (some 1014) .nil .nil) .nil) (.node (some 802) (.node (some 1182) .nil .nil) .nil))))
  (.node (some 132) (.node (some 193) (.node (some 289) (.node (some 473) (.node (some 875) .nil
  .nil) (.node (some 1241) .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil) .nil))
  (.node (some 387) (.node (some 562) (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node
  (some 1175) .nil .nil) .nil))) (.node (some 248) (.node (some 336) (.node (some 526) (.node
  (some 909) .nil .nil) .nil) (.node (some 701) (.node (some 1117) .nil .nil) .nil)) (.node (some
  429) (.node (some 628) (.node (some 1036) .nil .nil) .nil) (.node (some 835) (.node (some 1215)
  .nil .nil) .nil))))) (.node (some 81) (.node (some 117) (.node (some 181) (.node (some 283)
  (.node (some 458) (.node (some 869) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 646)
  (.node (some 1075) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 973) .nil
  .nil) .nil) (.node (some 767) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node
  (some 327) (.node (some 525) (.node (some 906) .nil .nil) .nil) (.node (some 688) (.node (some
  1113) .nil .nil) .nil)) (.node (some 422) (.node (some 607) (.node (some 1021) .nil .nil) .nil)
  (.node (some 807) (.node (some 1204) .nil .nil) .nil)))) (.node (some 147) (.node (some 214)
  (.node (some 299) (.node (some 487) (.node (some 885) .nil .nil) (.node (some 1248) .nil .nil))
  (.node (some 666) (.node (some 1093) .nil .nil) .nil)) (.node (some 393) (.node (some 594)
  (.node (some 1006) .nil .nil) .nil) (.node (some 790) (.node (some 1179) .nil .nil) .nil)))
  (.node (some 261) (.node (some 353) (.node (some 533) (.node (some 939) .nil .nil) .nil) (.node
  (some 733) (.node (some 1144) .nil .nil) .nil)) (.node (some 443) (.node (some 633) (.node (some
  1042) .nil .nil) .nil) (.node (some 846) (.node (some 1217) .nil .nil) .nil))))))) (.node (some
  23) (.node (some 39) (.node (some 50) (.node (some 105) (.node (some 171) (.node (some 271)
  (.node (some 449) (.node (some 853) .nil .nil) (.node (some 1224) .nil .nil)) (.node (some 639)
  (.node (some 1047) .nil .nil) .nil)) (.node (some 374) (.node (some 550) (.node (some 964) .nil
  .nil) .nil) (.node (some 757) (.node (some 1158) .nil .nil) .nil))) (.node (some 232) (.node
  (some 310) (.node (some 487) (.node (some 896) .nil .nil) (.node (some 1248) .nil .nil)) (.node
  (some 670) (.node (some 1101) .nil .nil) .nil)) (.node (some 412) (.node (some 600) (.node (some
  1014) .nil .nil) .nil) (.node (some 795) (.node (some 1179) .nil .nil) .nil)))) (.node (some
  132) (.node (some 193) (.node (some 289) (.node (some 472) (.node (some 875) .nil .nil) (.node
  (some 1245) .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 382)
  (.node (some 561) (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node (some 1171) .nil
  .nil) .nil))) (.node (some 240) (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil)
  .nil) (.node (some 693) (.node (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 620)
  (.node (some 1032) .nil .nil) .nil) (.node (some 827) (.node (some 1209) .nil .nil) .nil)))))
  (.node (some 73) (.node (some 117) (.node (some 181) (.node (some 275) (.node (some 458) (.node
  (some 861) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 644) (.node (some 1067) .nil
  .nil) .nil)) (.node (some 378) (.node (some 553) (.node (some 965) .nil .nil) .nil) (.node (some
  761) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node (some 325) (.node (some 517)
  (.node (some 898) .nil .nil) .nil) (.node (some 688) (.node (some 1113) .nil .nil) .nil)) (.node
  (some 419) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some
  1206) .nil .nil) .nil)))) (.node (some 139) (.node (some 206) (.node (some 299) (.node (some
  484) (.node (some 885) .nil .nil) (.node (some 1246) .nil .nil)) (.node (some 658) (.node (some
  1093) .nil .nil) .nil)) (.node (some 393) (.node (some 586) (.node (some 998) .nil .nil) .nil)
  (.node (some 792) (.node (some 1175) .nil .nil) .nil))) (.node (some 257) (.node (some 345)
  (.node (some 533) (.node (some 931) .nil .nil) .nil) (.node (some 725) (.node (some 1136) .nil
  .nil) .nil)) (.node (some 447) (.node (some 633) (.node (some 1036) .nil .nil) .nil) (.node
  (some 846) (.node (some 1215) .nil .nil) .nil)))))) (.node (some 45) (.node (some 57) (.node
  (some 117) (.node (some 177) (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil)
  (.node (some 1227) .nil .nil)) (.node (some 639) (.node (some 1051) .nil .nil) .nil)) (.node
  (some 374) (.node (some 548) (.node (some 962) .nil .nil) .nil) (.node (some 757) (.node (some
  1162) .nil .nil) .nil))) (.node (some 232) (.node (some 327) (.node (some 501) (.node (some 895)
  .nil .nil) .nil) (.node (some 676) (.node (some 1113) .nil .nil) .nil)) (.node (some 415) (.node
  (some 603) (.node (some 1015) .nil .nil) .nil) (.node (some 807) (.node (some 1190) .nil .nil)
  .nil)))) (.node (some 132) (.node (some 193) (.node (some 293) (.node (some 476) (.node (some
  879) .nil .nil) (.node (some 1243) .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil)
  .nil)) (.node (some 393) (.node (some 570) (.node (some 982) .nil .nil) .nil) (.node (some 776)
  (.node (some 1171) .nil .nil) .nil))) (.node (some 256) (.node (some 336) (.node (some 533)
  (.node (some 915) .nil .nil) .nil) (.node (some 709) (.node (some 1120) .nil .nil) .nil)) (.node
  (some 431) (.node (some 633) (.node (some 1032) .nil .nil) .nil) (.node (some 843) (.node (some
  1215) .nil .nil) .nil))))) (.node (some 89) (.node (some 122) (.node (some 189) (.node (some
  289) (.node (some 466) (.node (some 875) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some
  648) (.node (some 1083) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975)
  .nil .nil) .nil) (.node (some 771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239)
  (.node (some 328) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node
  (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 607) (.node (some 1021) .nil .nil)
  .nil) (.node (some 811) (.node (some 1205) .nil .nil) .nil)))) (.node (some 155) (.node (some
  222) (.node (some 299) (.node (some 487) (.node (some 885) .nil .nil) (.node (some 1248) .nil
  .nil)) (.node (some 670) (.node (some 1093) .nil .nil) .nil)) (.node (some 396) (.node (some
  600) (.node (some 1014) .nil .nil) .nil) (.node (some 791) (.node (some 1179) .nil .nil) .nil)))
  (.node (some 261) (.node (some 361) (.node (some 535) (.node (some 947) .nil .nil) .nil) (.node
  (some 741) (.node (some 1152) .nil .nil) .nil)) (.node (some 445) (.node (some 638) (.node (some
  1047) .nil .nil) .nil) (.node (some 846) (.node (some 1226) .nil .nil) .nil)))))))) (.node (some
  11) (.node (some 19) (.node (some 35) (.node (some 48) (.node (some 101) (.node (some 167)
  (.node (some 270) (.node (some 447) (.node (some 853) .nil .nil) (.node (some 1222) .nil .nil))
  (.node (some 639) (.node (some 1047) .nil .nil) .nil)) (.node (some 373) (.node (some 547)
  (.node (some 959) .nil .nil) .nil) (.node (some 753) (.node (some 1162) .nil .nil) .nil)))
  (.node (some 232) (.node (some 306) (.node (some 487) (.node (some 892) .nil .nil) (.node (some
  1248) .nil .nil)) (.node (some 668) (.node (some 1097) .nil .nil) .nil)) (.node (some 408)
  (.node (some 600) (.node (some 1014) .nil .nil) .nil) (.node (some 795) (.node (some 1179) .nil
  .nil) .nil)))) (.node (some 132) (.node (some 193) (.node (some 286) (.node (some 476) (.node
  (some 872) .nil .nil) (.node (some 1240) .nil .nil)) (.node (some 652) (.node (some 1086) .nil
  .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975) .nil .nil) .nil) (.node (some
  771) (.node (some 1167) .nil .nil) .nil))) (.node (some 239) (.node (some 336) (.node (some 526)
  (.node (some 909) .nil .nil) .nil) (.node (some 689) (.node (some 1117) .nil .nil) .nil)) (.node
  (some 429) (.node (some 616) (.node (some 1028) .nil .nil) .nil) (.node (some 823) (.node (some
  1209) .nil .nil) .nil))))) (.node (some 69) (.node (some 117) (.node (some 181) (.node (some
  271) (.node (some 458) (.node (some 857) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some
  648) (.node (some 1063) .nil .nil) .nil)) (.node (some 374) (.node (some 550) (.node (some 964)
  .nil .nil) .nil) (.node (some 761) (.node (some 1166) .nil .nil) .nil))) (.node (some 235)
  (.node (some 323) (.node (some 513) (.node (some 898) .nil .nil) .nil) (.node (some 688) (.node
  (some 1111) .nil .nil) .nil)) (.node (some 419) (.node (some 607) (.node (some 1021) .nil .nil)
  .nil) (.node (some 807) (.node (some 1202) .nil .nil) .nil)))) (.node (some 135) (.node (some
  202) (.node (some 299) (.node (some 480) (.node (some 885) .nil .nil) (.node (some 1245) .nil
  .nil)) (.node (some 654) (.node (some 1093) .nil .nil) .nil)) (.node (some 393) (.node (some
  582) (.node (some 994) .nil .nil) .nil) (.node (some 788) (.node (some 1175) .nil .nil) .nil)))
  (.node (some 257) (.node (some 341) (.node (some 533) (.node (some 927) .nil .nil) .nil) (.node
  (some 721) (.node (some 1132) .nil .nil) .nil)) (.node (some 443) (.node (some 631) (.node (some
  1036) .nil .nil) .nil) (.node (some 846) (.node (some 1215) .nil .nil) .nil)))))) (.node (some
  50) (.node (some 53) (.node (some 117) (.node (some 181) (.node (some 271) (.node (some 458)
  (.node (some 853) .nil .nil) (.node (some 1226) .nil .nil)) (.node (some 639) (.node (some 1047)
  .nil .nil) .nil)) (.node (some 374) (.node (some 546) (.node (some 960) .nil .nil) .nil) (.node
  (some 757) (.node (some 1162) .nil .nil) .nil))) (.node (some 232) (.node (some 322) (.node
  (some 497) (.node (some 894) .nil .nil) .nil) (.node (some 672) (.node (some 1113) .nil .nil)
  .nil)) (.node (some 414) (.node (some 600) (.node (some 1014) .nil .nil) .nil) (.node (some 806)
  (.node (some 1186) .nil .nil) .nil)))) (.node (some 132) (.node (some 193) (.node (some 289)
  (.node (some 476) (.node (some 875) .nil .nil) (.node (some 1241) .nil .nil)) (.node (some 652)
  (.node (some 1086) .nil .nil) .nil)) (.node (some 391) (.node (some 566) (.node (some 978) .nil
  .nil) .nil) (.node (some 772) (.node (some 1171) .nil .nil) .nil))) (.node (some 252) (.node
  (some 336) (.node (some 530) (.node (some 911) .nil .nil) .nil) (.node (some 705) (.node (some
  1117) .nil .nil) .nil)) (.node (some 429) (.node (some 633) (.node (some 1032) .nil .nil) .nil)
  (.node (some 839) (.node (some 1215) .nil .nil) .nil))))) (.node (some 85) (.node (some 118)
  (.node (some 185) (.node (some 287) (.node (some 462) (.node (some 873) .nil .nil) (.node (some
  1232) .nil .nil)) (.node (some 648) (.node (some 1079) .nil .nil) .nil)) (.node (some 382)
  (.node (some 561) (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node (some 1166) .nil
  .nil) .nil))) (.node (some 239) (.node (some 327) (.node (some 526) (.node (some 909) .nil .nil)
  .nil) (.node (some 688) (.node (some 1115) .nil .nil) .nil)) (.node (some 426) (.node (some 607)
  (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1205) .nil .nil) .nil))))
  (.node (some 151) (.node (some 218) (.node (some 299) (.node (some 487) (.node (some 885) .nil
  .nil) (.node (some 1248) .nil .nil)) (.node (some 670) (.node (some 1093) .nil .nil) .nil))
  (.node (some 393) (.node (some 598) (.node (some 1010) .nil .nil) .nil) (.node (some 791) (.node
  (some 1179) .nil .nil) .nil))) (.node (some 261) (.node (some 357) (.node (some 533) (.node
  (some 943) .nil .nil) .nil) (.node (some 737) (.node (some 1148) .nil .nil) .nil)) (.node (some
  443) (.node (some 634) (.node (some 1046) .nil .nil) .nil) (.node (some 846) (.node (some 1221)
  .nil .nil) .nil))))))) (.node (some 27) (.node (some 43) (.node (some 50) (.node (some 109)
  (.node (some 175) (.node (some 271) (.node (some 453) (.node (some 853) .nil .nil) (.node (some
  1226) .nil .nil)) (.node (some 639) (.node (some 1047) .nil .nil) .nil)) (.node (some 374)
  (.node (some 545) (.node (some 964) .nil .nil) .nil) (.node (some 761) (.node (some 1158) .nil
  .nil) .nil))) (.node (some 232) (.node (some 314) (.node (some 489) (.node (some 898) .nil .nil)
  .nil) (.node (some 670) (.node (some 1105) .nil .nil) .nil)) (.node (some 416) (.node (some 600)
  (.node (some 1014) .nil .nil) .nil) (.node (some 798) (.node (some 1179) .nil .nil) .nil))))
  (.node (some 132) (.node (some 193) (.node (some 289) (.node (some 472) (.node (some 875) .nil
  .nil) (.node (some 1245) .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil) .nil))
  (.node (some 383) (.node (some 561) (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node
  (some 1175) .nil .nil) .nil))) (.node (some 244) (.node (some 336) (.node (some 526) (.node
  (some 909) .nil .nil) .nil) (.node (some 697) (.node (some 1117) .nil .nil) .nil)) (.node (some
  429) (.node (some 624) (.node (some 1036) .nil .nil) .nil) (.node (some 831) (.node (some 1212)
  .nil .nil) .nil))))) (.node (some 77) (.node (some 117) (.node (some 181) (.node (some 279)
  (.node (some 458) (.node (some 865) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 644)
  (.node (some 1071) .nil .nil) .nil)) (.node (some 382) (.node (some 557) (.node (some 969) .nil
  .nil) .nil) (.node (some 763) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node
  (some 327) (.node (some 521) (.node (some 902) .nil .nil) .nil) (.node (some 688) (.node (some
  1113) .nil .nil) .nil)) (.node (some 419) (.node (some 607) (.node (some 1021) .nil .nil) .nil)
  (.node (some 807) (.node (some 1209) .nil .nil) .nil)))) (.node (some 143) (.node (some 210)
  (.node (some 299) (.node (some 487) (.node (some 885) .nil .nil) (.node (some 1248) .nil .nil))
  (.node (some 662) (.node (some 1093) .nil .nil) .nil)) (.node (some 393) (.node (some 590)
  (.node (some 1002) .nil .nil) .nil) (.node (some 795) (.node (some 1177) .nil .nil) .nil)))
  (.node (some 259) (.node (some 349) (.node (some 533) (.node (some 935) .nil .nil) .nil) (.node
  (some 729) (.node (some 1140) .nil .nil) .nil)) (.node (some 447) (.node (some 633) (.node (some
  1038) .nil .nil) .nil) (.node (some 846) (.node (some 1215) .nil .nil) .nil)))))) (.node (some
  46) (.node (some 61) (.node (some 117) (.node (some 177) (.node (some 271) (.node (some 458)
  (.node (some 853) .nil .nil) (.node (some 1231) .nil .nil)) (.node (some 643) (.node (some 1055)
  .nil .nil) .nil)) (.node (some 374) (.node (some 550) (.node (some 964) .nil .nil) .nil) (.node
  (some 759) (.node (some 1162) .nil .nil) .nil))) (.node (some 232) (.node (some 327) (.node
  (some 505) (.node (some 898) .nil .nil) .nil) (.node (some 680) (.node (some 1109) .nil .nil)
  .nil)) (.node (some 415) (.node (some 607) (.node (some 1019) .nil .nil) .nil) (.node (some 807)
  (.node (some 1194) .nil .nil) .nil)))) (.node (some 132) (.node (some 194) (.node (some 297)
  (.node (some 476) (.node (some 883) .nil .nil) (.node (some 1245) .nil .nil)) (.node (some 652)
  (.node (some 1088) .nil .nil) .nil)) (.node (some 393) (.node (some 574) (.node (some 986) .nil
  .nil) .nil) (.node (some 780) (.node (some 1173) .nil .nil) .nil))) (.node (some 261) (.node
  (some 336) (.node (some 533) (.node (some 919) .nil .nil) .nil) (.node (some 713) (.node (some
  1124) .nil .nil) .nil)) (.node (some 435) (.node (some 629) (.node (some 1034) .nil .nil) .nil)
  (.node (some 846) (.node (some 1215) .nil .nil) .nil))))) (.node (some 93) (.node (some 126)
  (.node (some 193) (.node (some 285) (.node (some 470) (.node (some 871) .nil .nil) (.node (some
  1232) .nil .nil)) (.node (some 648) (.node (some 1086) .nil .nil) .nil)) (.node (some 382)
  (.node (some 561) (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node (some 1166) .nil
  .nil) .nil))) (.node (some 239) (.node (some 332) (.node (some 526) (.node (some 909) .nil .nil)
  .nil) (.node (some 688) (.node (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 608)
  (.node (some 1021) .nil .nil) .nil) (.node (some 815) (.node (some 1207) .nil .nil) .nil))))
  (.node (some 159) (.node (some 226) (.node (some 299) (.node (some 487) (.node (some 885) .nil
  .nil) (.node (some 1248) .nil .nil)) (.node (some 666) (.node (some 1093) .nil .nil) .nil))
  (.node (some 400) (.node (some 600) (.node (some 1014) .nil .nil) .nil) (.node (some 793) (.node
  (some 1179) .nil .nil) .nil))) (.node (some 262) (.node (some 365) (.node (some 539) (.node
  (some 951) .nil .nil) .nil) (.node (some 745) (.node (some 1156) .nil .nil) .nil)) (.node (some
  447) (.node (some 639) (.node (some 1047) .nil .nil) .nil) (.node (some 848) (.node (some 1226)
  .nil .nil) .nil))))))))) (.node (some 5) (.node (some 9) (.node (some 17) (.node (some 33)
  (.node (some 48) (.node (some 99) (.node (some 165) (.node (some 268) (.node (some 447) (.node
  (some 853) .nil .nil) (.node (some 1222) .nil .nil)) (.node (some 639) (.node (some 1047) .nil
  .nil) .nil)) (.node (some 371) (.node (some 545) (.node (some 957) .nil .nil) .nil) (.node (some
  751) (.node (some 1162) .nil .nil) .nil))) (.node (some 232) (.node (some 304) (.node (some 487)
  (.node (some 890) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 667) (.node (some 1095)
  .nil .nil) .nil)) (.node (some 406) (.node (some 600) (.node (some 1014) .nil .nil) .nil) (.node
  (some 795) (.node (some 1179) .nil .nil) .nil)))) (.node (some 132) (.node (some 193) (.node
  (some 285) (.node (some 476) (.node (some 871) .nil .nil) (.node (some 1238) .nil .nil)) (.node
  (some 651) (.node (some 1086) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some
  975) .nil .nil) .nil) (.node (some 771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239)
  (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node
  (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 614) (.node (some 1026) .nil .nil)
  .nil) (.node (some 821) (.node (some 1209) .nil .nil) .nil))))) (.node (some 67) (.node (some
  117) (.node (some 179) (.node (some 271) (.node (some 458) (.node (some 855) .nil .nil) (.node
  (some 1232) .nil .nil)) (.node (some 648) (.node (some 1061) .nil .nil) .nil)) (.node (some 374)
  (.node (some 550) (.node (some 964) .nil .nil) .nil) (.node (some 761) (.node (some 1164) .nil
  .nil) .nil))) (.node (some 233) (.node (some 323) (.node (some 511) (.node (some 898) .nil .nil)
  .nil) (.node (some 686) (.node (some 1110) .nil .nil) .nil)) (.node (some 419) (.node (some 607)
  (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1200) .nil .nil) .nil))))
  (.node (some 133) (.node (some 200) (.node (some 299) (.node (some 478) (.node (some 885) .nil
  .nil) (.node (some 1245) .nil .nil)) (.node (some 652) (.node (some 1093) .nil .nil) .nil))
  (.node (some 393) (.node (some 580) (.node (some 992) .nil .nil) .nil) (.node (some 786) (.node
  (some 1175) .nil .nil) .nil))) (.node (some 256) (.node (some 339) (.node (some 533) (.node
  (some 925) .nil .nil) .nil) (.node (some 719) (.node (some 1130) .nil .nil) .nil)) (.node (some
  441) (.node (some 629) (.node (some 1036) .nil .nil) .nil) (.node (some 846) (.node (some 1215)
  .nil .nil) .nil)))))) (.node (some 50) (.node (some 51) (.node (some 115) (.node (some 181)
  (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil) (.node (some 1226) .nil .nil))
  (.node (some 639) (.node (some 1047) .nil .nil) .nil)) (.node (some 374) (.node (some 546)
  (.node (some 960) .nil .nil) .nil) (.node (some 757) (.node (some 1160) .nil .nil) .nil)))
  (.node (some 232) (.node (some 320) (.node (some 495) (.node (some 894) .nil .nil) .nil) (.node
  (some 670) (.node (some 1111) .nil .nil) .nil)) (.node (some 419) (.node (some 600) (.node (some
  1014) .nil .nil) .nil) (.node (some 804) (.node (some 1184) .nil .nil) .nil)))) (.node (some
  132) (.node (some 193) (.node (some 289) (.node (some 474) (.node (some 875) .nil .nil) (.node
  (some 1241) .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 389)
  (.node (some 564) (.node (some 976) .nil .nil) .nil) (.node (some 771) (.node (some 1171) .nil
  .nil) .nil))) (.node (some 250) (.node (some 336) (.node (some 528) (.node (some 909) .nil .nil)
  .nil) (.node (some 703) (.node (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 630)
  (.node (some 1032) .nil .nil) .nil) (.node (some 837) (.node (some 1215) .nil .nil) .nil)))))
  (.node (some 83) (.node (some 117) (.node (some 183) (.node (some 285) (.node (some 460) (.node
  (some 871) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 646) (.node (some 1077) .nil
  .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975) .nil .nil) .nil) (.node (some
  769) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node (some 327) (.node (some 526)
  (.node (some 908) .nil .nil) .nil) (.node (some 688) (.node (some 1113) .nil .nil) .nil)) (.node
  (some 424) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some
  1205) .nil .nil) .nil)))) (.node (some 149) (.node (some 216) (.node (some 299) (.node (some
  487) (.node (some 885) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 668) (.node (some
  1093) .nil .nil) .nil)) (.node (some 393) (.node (some 596) (.node (some 1008) .nil .nil) .nil)
  (.node (some 791) (.node (some 1179) .nil .nil) .nil))) (.node (some 261) (.node (some 355)
  (.node (some 533) (.node (some 941) .nil .nil) .nil) (.node (some 735) (.node (some 1146) .nil
  .nil) .nil)) (.node (some 443) (.node (some 633) (.node (some 1044) .nil .nil) .nil) (.node
  (some 846) (.node (some 1219) .nil .nil) .nil))))))) (.node (some 25) (.node (some 41) (.node
  (some 50) (.node (some 107) (.node (some 173) (.node (some 271) (.node (some 451) (.node (some
  853) .nil .nil) (.node (some 1224) .nil .nil)) (.node (some 639) (.node (some 1047) .nil .nil)
  .nil)) (.node (some 374) (.node (some 550) (.node (some 964) .nil .nil) .nil) (.node (some 759)
  (.node (some 1158) .nil .nil) .nil))) (.node (some 232) (.node (some 312) (.node (some 487)
  (.node (some 898) .nil .nil) (.node (some 1249) .nil .nil)) (.node (some 670) (.node (some 1103)
  .nil .nil) .nil)) (.node (some 414) (.node (some 600) (.node (some 1014) .nil .nil) .nil) (.node
  (some 796) (.node (some 1179) .nil .nil) .nil)))) (.node (some 132) (.node (some 193) (.node
  (some 289) (.node (some 472) (.node (some 875) .nil .nil) (.node (some 1245) .nil .nil)) (.node
  (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some
  975) .nil .nil) .nil) (.node (some 771) (.node (some 1173) .nil .nil) .nil))) (.node (some 242)
  (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 695) (.node
  (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 622) (.node (some 1034) .nil .nil)
  .nil) (.node (some 829) (.node (some 1210) .nil .nil) .nil))))) (.node (some 75) (.node (some
  117) (.node (some 181) (.node (some 277) (.node (some 458) (.node (some 863) .nil .nil) (.node
  (some 1232) .nil .nil)) (.node (some 644) (.node (some 1069) .nil .nil) .nil)) (.node (some 380)
  (.node (some 555) (.node (some 967) .nil .nil) .nil) (.node (some 761) (.node (some 1166) .nil
  .nil) .nil))) (.node (some 239) (.node (some 325) (.node (some 519) (.node (some 900) .nil .nil)
  .nil) (.node (some 688) (.node (some 1113) .nil .nil) .nil)) (.node (some 419) (.node (some 607)
  (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1209) .nil .nil) .nil))))
  (.node (some 141) (.node (some 208) (.node (some 299) (.node (some 486) (.node (some 885) .nil
  .nil) (.node (some 1248) .nil .nil)) (.node (some 660) (.node (some 1093) .nil .nil) .nil))
  (.node (some 393) (.node (some 588) (.node (some 1000) .nil .nil) .nil) (.node (some 795) (.node
  (some 1175) .nil .nil) .nil))) (.node (some 257) (.node (some 347) (.node (some 533) (.node
  (some 933) .nil .nil) .nil) (.node (some 727) (.node (some 1138) .nil .nil) .nil)) (.node (some
  447) (.node (some 633) (.node (some 1036) .nil .nil) .nil) (.node (some 846) (.node (some 1215)
  .nil .nil) .nil)))))) (.node (some 46) (.node (some 59) (.node (some 117) (.node (some 177)
  (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil) (.node (some 1229) .nil .nil))
  (.node (some 641) (.node (some 1053) .nil .nil) .nil)) (.node (some 374) (.node (some 550)
  (.node (some 962) .nil .nil) .nil) (.node (some 758) (.node (some 1162) .nil .nil) .nil)))
  (.node (some 232) (.node (some 327) (.node (some 503) (.node (some 896) .nil .nil) .nil) (.node
  (some 678) (.node (some 1109) .nil .nil) .nil)) (.node (some 415) (.node (some 605) (.node (some
  1017) .nil .nil) .nil) (.node (some 807) (.node (some 1192) .nil .nil) .nil)))) (.node (some
  132) (.node (some 193) (.node (some 295) (.node (some 476) (.node (some 881) .nil .nil) (.node
  (some 1243) .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 393)
  (.node (some 572) (.node (some 984) .nil .nil) .nil) (.node (some 778) (.node (some 1172) .nil
  .nil) .nil))) (.node (some 258) (.node (some 336) (.node (some 533) (.node (some 917) .nil .nil)
  .nil) (.node (some 711) (.node (some 1122) .nil .nil) .nil)) (.node (some 433) (.node (some 628)
  (.node (some 1033) .nil .nil) .nil) (.node (some 845) (.node (some 1215) .nil .nil) .nil)))))
  (.node (some 91) (.node (some 124) (.node (some 191) (.node (some 289) (.node (some 468) (.node
  (some 875) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 648) (.node (some 1085) .nil
  .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975) .nil .nil) .nil) (.node (some
  771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node (some 330) (.node (some 526)
  (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node (some 1117) .nil .nil) .nil)) (.node
  (some 429) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 813) (.node (some
  1207) .nil .nil) .nil)))) (.node (some 157) (.node (some 224) (.node (some 299) (.node (some
  487) (.node (some 885) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 666) (.node (some
  1093) .nil .nil) .nil)) (.node (some 398) (.node (some 600) (.node (some 1014) .nil .nil) .nil)
  (.node (some 793) (.node (some 1179) .nil .nil) .nil))) (.node (some 261) (.node (some 363)
  (.node (some 537) (.node (some 949) .nil .nil) .nil) (.node (some 743) (.node (some 1154) .nil
  .nil) .nil)) (.node (some 447) (.node (some 639) (.node (some 1047) .nil .nil) .nil) (.node
  (some 846) (.node (some 1226) .nil .nil) .nil)))))))) (.node (some 13) (.node (some 21) (.node
  (some 37) (.node (some 50) (.node (some 103) (.node (some 169) (.node (some 271) (.node (some
  447) (.node (some 853) .nil .nil) (.node (some 1222) .nil .nil)) (.node (some 639) (.node (some
  1047) .nil .nil) .nil)) (.node (some 374) (.node (some 550) (.node (some 961) .nil .nil) .nil)
  (.node (some 755) (.node (some 1162) .nil .nil) .nil))) (.node (some 232) (.node (some 308)
  (.node (some 487) (.node (some 894) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 670)
  (.node (some 1099) .nil .nil) .nil)) (.node (some 410) (.node (some 600) (.node (some 1014) .nil
  .nil) .nil) (.node (some 795) (.node (some 1179) .nil .nil) .nil)))) (.node (some 132) (.node
  (some 193) (.node (some 287) (.node (some 476) (.node (some 873) .nil .nil) (.node (some 1242)
  .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 382) (.node
  (some 561) (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node (some 1169) .nil .nil)
  .nil))) (.node (some 239) (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil) .nil)
  (.node (some 691) (.node (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 618)
  (.node (some 1030) .nil .nil) .nil) (.node (some 825) (.node (some 1209) .nil .nil) .nil)))))
  (.node (some 71) (.node (some 117) (.node (some 181) (.node (some 273) (.node (some 458) (.node
  (some 859) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 643) (.node (some 1065) .nil
  .nil) .nil)) (.node (some 376) (.node (some 551) (.node (some 964) .nil .nil) .nil) (.node (some
  761) (.node (some 1166) .nil .nil) .nil))) (.node (some 237) (.node (some 323) (.node (some 515)
  (.node (some 898) .nil .nil) .nil) (.node (some 688) (.node (some 1113) .nil .nil) .nil)) (.node
  (some 419) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some
  1204) .nil .nil) .nil)))) (.node (some 137) (.node (some 204) (.node (some 299) (.node (some
  482) (.node (some 885) .nil .nil) (.node (some 1245) .nil .nil)) (.node (some 656) (.node (some
  1093) .nil .nil) .nil)) (.node (some 393) (.node (some 584) (.node (some 996) .nil .nil) .nil)
  (.node (some 790) (.node (some 1175) .nil .nil) .nil))) (.node (some 257) (.node (some 343)
  (.node (some 533) (.node (some 929) .nil .nil) .nil) (.node (some 723) (.node (some 1134) .nil
  .nil) .nil)) (.node (some 445) (.node (some 631) (.node (some 1036) .nil .nil) .nil) (.node
  (some 846) (.node (some 1215) .nil .nil) .nil)))))) (.node (some 50) (.node (some 55) (.node
  (some 117) (.node (some 181) (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil)
  (.node (some 1226) .nil .nil)) (.node (some 639) (.node (some 1049) .nil .nil) .nil)) (.node
  (some 374) (.node (some 548) (.node (some 960) .nil .nil) .nil) (.node (some 757) (.node (some
  1162) .nil .nil) .nil))) (.node (some 232) (.node (some 324) (.node (some 499) (.node (some 894)
  .nil .nil) .nil) (.node (some 674) (.node (some 1113) .nil .nil) .nil)) (.node (some 415) (.node
  (some 601) (.node (some 1014) .nil .nil) .nil) (.node (some 807) (.node (some 1188) .nil .nil)
  .nil)))) (.node (some 132) (.node (some 193) (.node (some 291) (.node (some 476) (.node (some
  877) .nil .nil) (.node (some 1241) .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil)
  .nil)) (.node (some 393) (.node (some 568) (.node (some 980) .nil .nil) .nil) (.node (some 774)
  (.node (some 1171) .nil .nil) .nil))) (.node (some 254) (.node (some 336) (.node (some 532)
  (.node (some 913) .nil .nil) .nil) (.node (some 707) (.node (some 1118) .nil .nil) .nil)) (.node
  (some 429) (.node (some 633) (.node (some 1032) .nil .nil) .nil) (.node (some 841) (.node (some
  1215) .nil .nil) .nil))))) (.node (some 87) (.node (some 120) (.node (some 187) (.node (some
  289) (.node (some 464) (.node (some 875) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some
  648) (.node (some 1081) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975)
  .nil .nil) .nil) (.node (some 771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239)
  (.node (some 327) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node
  (some 1117) .nil .nil) .nil)) (.node (some 428) (.node (some 607) (.node (some 1021) .nil .nil)
  .nil) (.node (some 809) (.node (some 1205) .nil .nil) .nil)))) (.node (some 153) (.node (some
  220) (.node (some 299) (.node (some 487) (.node (some 885) .nil .nil) (.node (some 1248) .nil
  .nil)) (.node (some 670) (.node (some 1093) .nil .nil) .nil)) (.node (some 394) (.node (some
  600) (.node (some 1012) .nil .nil) .nil) (.node (some 791) (.node (some 1179) .nil .nil) .nil)))
  (.node (some 261) (.node (some 359) (.node (some 533) (.node (some 945) .nil .nil) .nil) (.node
  (some 739) (.node (some 1150) .nil .nil) .nil)) (.node (some 444) (.node (some 636) (.node (some
  1047) .nil .nil) .nil) (.node (some 846) (.node (some 1223) .nil .nil) .nil))))))) (.node (some
  29) (.node (some 45) (.node (some 50) (.node (some 111) (.node (some 177) (.node (some 271)
  (.node (some 455) (.node (some 853) .nil .nil) (.node (some 1226) .nil .nil)) (.node (some 639)
  (.node (some 1047) .nil .nil) .nil)) (.node (some 374) (.node (some 546) (.node (some 959) .nil
  .nil) .nil) (.node (some 761) (.node (some 1158) .nil .nil) .nil))) (.node (some 232) (.node
  (some 316) (.node (some 491) (.node (some 898) .nil .nil) .nil) (.node (some 670) (.node (some
  1107) .nil .nil) .nil)) (.node (some 419) (.node (some 600) (.node (some 1014) .nil .nil) .nil)
  (.node (some 800) (.node (some 1180) .nil .nil) .nil)))) (.node (some 132) (.node (some 193)
  (.node (some 289) (.node (some 472) (.node (some 875) .nil .nil) (.node (some 1240) .nil .nil))
  (.node (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 385) (.node (some 561)
  (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node (some 1175) .nil .nil) .nil)))
  (.node (some 246) (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node
  (some 699) (.node (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 626) (.node (some
  1036) .nil .nil) .nil) (.node (some 833) (.node (some 1214) .nil .nil) .nil))))) (.node (some
  79) (.node (some 117) (.node (some 181) (.node (some 281) (.node (some 458) (.node (some 867)
  .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 644) (.node (some 1073) .nil .nil) .nil))
  (.node (some 382) (.node (some 559) (.node (some 971) .nil .nil) .nil) (.node (some 765) (.node
  (some 1166) .nil .nil) .nil))) (.node (some 239) (.node (some 327) (.node (some 523) (.node
  (some 904) .nil .nil) .nil) (.node (some 688) (.node (some 1113) .nil .nil) .nil)) (.node (some
  420) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1209)
  .nil .nil) .nil)))) (.node (some 145) (.node (some 212) (.node (some 299) (.node (some 487)
  (.node (some 885) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 664) (.node (some 1093)
  .nil .nil) .nil)) (.node (some 393) (.node (some 592) (.node (some 1004) .nil .nil) .nil) (.node
  (some 795) (.node (some 1179) .nil .nil) .nil))) (.node (some 259) (.node (some 351) (.node
  (some 533) (.node (some 937) .nil .nil) .nil) (.node (some 731) (.node (some 1142) .nil .nil)
  .nil)) (.node (some 443) (.node (some 633) (.node (some 1040) .nil .nil) .nil) (.node (some 846)
  (.node (some 1215) .nil .nil) .nil)))))) (.node (some 46) (.node (some 63) (.node (some 117)
  (.node (some 177) (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil) (.node (some
  1232) .nil .nil)) (.node (some 645) (.node (some 1057) .nil .nil) .nil)) (.node (some 374)
  (.node (some 550) (.node (some 964) .nil .nil) .nil) (.node (some 761) (.node (some 1162) .nil
  .nil) .nil))) (.node (some 232) (.node (some 322) (.node (some 507) (.node (some 898) .nil .nil)
  .nil) (.node (some 682) (.node (some 1109) .nil .nil) .nil)) (.node (some 417) (.node (some 607)
  (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1196) .nil .nil) .nil))))
  (.node (some 132) (.node (some 196) (.node (some 299) (.node (some 476) (.node (some 885) .nil
  .nil) (.node (some 1245) .nil .nil)) (.node (some 652) (.node (some 1090) .nil .nil) .nil))
  (.node (some 393) (.node (some 576) (.node (some 988) .nil .nil) .nil) (.node (some 782) (.node
  (some 1175) .nil .nil) .nil))) (.node (some 261) (.node (some 336) (.node (some 533) (.node
  (some 921) .nil .nil) .nil) (.node (some 715) (.node (some 1126) .nil .nil) .nil)) (.node (some
  437) (.node (some 629) (.node (some 1036) .nil .nil) .nil) (.node (some 846) (.node (some 1215)
  .nil .nil) .nil))))) (.node (some 95) (.node (some 128) (.node (some 193) (.node (some 285)
  (.node (some 472) (.node (some 871) .nil .nil) (.node (some 1234) .nil .nil)) (.node (some 648)
  (.node (some 1086) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975) .nil
  .nil) .nil) (.node (some 771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node
  (some 334) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node (some
  1117) .nil .nil) .nil)) (.node (some 429) (.node (some 610) (.node (some 1022) .nil .nil) .nil)
  (.node (some 817) (.node (some 1209) .nil .nil) .nil)))) (.node (some 161) (.node (some 228)
  (.node (some 300) (.node (some 487) (.node (some 886) .nil .nil) (.node (some 1248) .nil .nil))
  (.node (some 666) (.node (some 1093) .nil .nil) .nil)) (.node (some 402) (.node (some 600)
  (.node (some 1014) .nil .nil) .nil) (.node (some 795) (.node (some 1179) .nil .nil) .nil)))
  (.node (some 264) (.node (some 367) (.node (some 541) (.node (some 953) .nil .nil) .nil) (.node
  (some 747) (.node (some 1158) .nil .nil) .nil)) (.node (some 447) (.node (some 639) (.node (some
  1047) .nil .nil) .nil) (.node (some 850) (.node (some 1221) .nil .nil) .nil)))))))))) (.node
  (some 2) (.node (some 4) (.node (some 8) (.node (some 16) (.node (some 32) (.node (some 47)
  (.node (some 98) (.node (some 164) (.node (some 267) (.node (some 447) (.node (some 853) .nil
  .nil) (.node (some 1222) .nil .nil)) (.node (some 639) (.node (some 1047) .nil .nil) .nil))
  (.node (some 370) (.node (some 544) (.node (some 956) .nil .nil) .nil) (.node (some 750) (.node
  (some 1162) .nil .nil) .nil))) (.node (some 231) (.node (some 303) (.node (some 487) (.node
  (some 889) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 666) (.node (some 1094) .nil
  .nil) .nil)) (.node (some 405) (.node (some 600) (.node (some 1014) .nil .nil) .nil) (.node
  (some 795) (.node (some 1179) .nil .nil) .nil)))) (.node (some 131) (.node (some 193) (.node
  (some 285) (.node (some 476) (.node (some 871) .nil .nil) (.node (some 1237) .nil .nil)) (.node
  (some 650) (.node (some 1086) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some
  975) .nil .nil) .nil) (.node (some 771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239)
  (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node
  (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 613) (.node (some 1025) .nil .nil)
  .nil) (.node (some 820) (.node (some 1209) .nil .nil) .nil))))) (.node (some 66) (.node (some
  117) (.node (some 179) (.node (some 271) (.node (some 458) (.node (some 854) .nil .nil) (.node
  (some 1232) .nil .nil)) (.node (some 648) (.node (some 1060) .nil .nil) .nil)) (.node (some 374)
  (.node (some 550) (.node (some 964) .nil .nil) .nil) (.node (some 761) (.node (some 1163) .nil
  .nil) .nil))) (.node (some 232) (.node (some 323) (.node (some 510) (.node (some 898) .nil .nil)
  .nil) (.node (some 685) (.node (some 1109) .nil .nil) .nil)) (.node (some 419) (.node (some 607)
  (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1199) .nil .nil) .nil))))
  (.node (some 132) (.node (some 199) (.node (some 299) (.node (some 477) (.node (some 885) .nil
  .nil) (.node (some 1245) .nil .nil)) (.node (some 652) (.node (some 1093) .nil .nil) .nil))
  (.node (some 393) (.node (some 579) (.node (some 991) .nil .nil) .nil) (.node (some 785) (.node
  (some 1175) .nil .nil) .nil))) (.node (some 261) (.node (some 338) (.node (some 533) (.node
  (some 924) .nil .nil) .nil) (.node (some 718) (.node (some 1129) .nil .nil) .nil)) (.node (some
  440) (.node (some 629) (.node (some 1036) .nil .nil) .nil) (.node (some 846) (.node (some 1215)
  .nil .nil) .nil)))))) (.node (some 48) (.node (some 50) (.node (some 114) (.node (some 181)
  (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil) (.node (some 1226) .nil .nil))
  (.node (some 639) (.node (some 1047) .nil .nil) .nil)) (.node (some 374) (.node (some 546)
  (.node (some 960) .nil .nil) .nil) (.node (some 756) (.node (some 1160) .nil .nil) .nil)))
  (.node (some 232) (.node (some 319) (.node (some 494) (.node (some 894) .nil .nil) .nil) (.node
  (some 670) (.node (some 1110) .nil .nil) .nil)) (.node (some 419) (.node (some 600) (.node (some
  1014) .nil .nil) .nil) (.node (some 803) (.node (some 1183) .nil .nil) .nil)))) (.node (some
  132) (.node (some 193) (.node (some 289) (.node (some 474) (.node (some 875) .nil .nil) (.node
  (some 1241) .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 388)
  (.node (some 563) (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node (some 1170) .nil
  .nil) .nil))) (.node (some 249) (.node (some 336) (.node (some 527) (.node (some 909) .nil .nil)
  .nil) (.node (some 702) (.node (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 629)
  (.node (some 1031) .nil .nil) .nil) (.node (some 836) (.node (some 1215) .nil .nil) .nil)))))
  (.node (some 82) (.node (some 117) (.node (some 182) (.node (some 284) (.node (some 459) (.node
  (some 870) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 646) (.node (some 1076) .nil
  .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 974) .nil .nil) .nil) (.node (some
  768) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node (some 327) (.node (some 526)
  (.node (some 907) .nil .nil) .nil) (.node (some 688) (.node (some 1113) .nil .nil) .nil)) (.node
  (some 423) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some
  1205) .nil .nil) .nil)))) (.node (some 148) (.node (some 215) (.node (some 299) (.node (some
  487) (.node (some 885) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 667) (.node (some
  1093) .nil .nil) .nil)) (.node (some 393) (.node (some 595) (.node (some 1007) .nil .nil) .nil)
  (.node (some 791) (.node (some 1179) .nil .nil) .nil))) (.node (some 261) (.node (some 354)
  (.node (some 533) (.node (some 940) .nil .nil) .nil) (.node (some 734) (.node (some 1145) .nil
  .nil) .nil)) (.node (some 443) (.node (some 633) (.node (some 1043) .nil .nil) .nil) (.node
  (some 846) (.node (some 1218) .nil .nil) .nil))))))) (.node (some 24) (.node (some 40) (.node
  (some 50) (.node (some 106) (.node (some 172) (.node (some 271) (.node (some 450) (.node (some
  853) .nil .nil) (.node (some 1224) .nil .nil)) (.node (some 639) (.node (some 1047) .nil .nil)
  .nil)) (.node (some 374) (.node (some 550) (.node (some 964) .nil .nil) .nil) (.node (some 758)
  (.node (some 1158) .nil .nil) .nil))) (.node (some 232) (.node (some 311) (.node (some 487)
  (.node (some 898) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 670) (.node (some 1102)
  .nil .nil) .nil)) (.node (some 413) (.node (some 600) (.node (some 1014) .nil .nil) .nil) (.node
  (some 795) (.node (some 1179) .nil .nil) .nil)))) (.node (some 132) (.node (some 193) (.node
  (some 289) (.node (some 472) (.node (some 875) .nil .nil) (.node (some 1245) .nil .nil)) (.node
  (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some
  975) .nil .nil) .nil) (.node (some 771) (.node (some 1172) .nil .nil) .nil))) (.node (some 241)
  (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 694) (.node
  (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 621) (.node (some 1033) .nil .nil)
  .nil) (.node (some 828) (.node (some 1209) .nil .nil) .nil))))) (.node (some 74) (.node (some
  117) (.node (some 181) (.node (some 276) (.node (some 458) (.node (some 862) .nil .nil) (.node
  (some 1232) .nil .nil)) (.node (some 644) (.node (some 1068) .nil .nil) .nil)) (.node (some 379)
  (.node (some 554) (.node (some 966) .nil .nil) .nil) (.node (some 761) (.node (some 1166) .nil
  .nil) .nil))) (.node (some 239) (.node (some 325) (.node (some 518) (.node (some 899) .nil .nil)
  .nil) (.node (some 688) (.node (some 1113) .nil .nil) .nil)) (.node (some 419) (.node (some 607)
  (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1207) .nil .nil) .nil))))
  (.node (some 140) (.node (some 207) (.node (some 299) (.node (some 485) (.node (some 885) .nil
  .nil) (.node (some 1247) .nil .nil)) (.node (some 659) (.node (some 1093) .nil .nil) .nil))
  (.node (some 393) (.node (some 587) (.node (some 999) .nil .nil) .nil) (.node (some 793) (.node
  (some 1175) .nil .nil) .nil))) (.node (some 257) (.node (some 346) (.node (some 533) (.node
  (some 932) .nil .nil) .nil) (.node (some 726) (.node (some 1137) .nil .nil) .nil)) (.node (some
  447) (.node (some 633) (.node (some 1036) .nil .nil) .nil) (.node (some 846) (.node (some 1215)
  .nil .nil) .nil)))))) (.node (some 46) (.node (some 58) (.node (some 117) (.node (some 177)
  (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil) (.node (some 1228) .nil .nil))
  (.node (some 640) (.node (some 1052) .nil .nil) .nil)) (.node (some 374) (.node (some 550)
  (.node (some 962) .nil .nil) .nil) (.node (some 757) (.node (some 1162) .nil .nil) .nil)))
  (.node (some 232) (.node (some 327) (.node (some 502) (.node (some 896) .nil .nil) .nil) (.node
  (some 677) (.node (some 1108) .nil .nil) .nil)) (.node (some 415) (.node (some 604) (.node (some
  1016) .nil .nil) .nil) (.node (some 807) (.node (some 1191) .nil .nil) .nil)))) (.node (some
  132) (.node (some 193) (.node (some 294) (.node (some 476) (.node (some 880) .nil .nil) (.node
  (some 1243) .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 393)
  (.node (some 571) (.node (some 983) .nil .nil) .nil) (.node (some 777) (.node (some 1171) .nil
  .nil) .nil))) (.node (some 257) (.node (some 336) (.node (some 533) (.node (some 916) .nil .nil)
  .nil) (.node (some 710) (.node (some 1121) .nil .nil) .nil)) (.node (some 432) (.node (some 633)
  (.node (some 1032) .nil .nil) .nil) (.node (some 844) (.node (some 1215) .nil .nil) .nil)))))
  (.node (some 90) (.node (some 123) (.node (some 190) (.node (some 289) (.node (some 467) (.node
  (some 875) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 648) (.node (some 1084) .nil
  .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975) .nil .nil) .nil) (.node (some
  771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node (some 329) (.node (some 526)
  (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node (some 1117) .nil .nil) .nil)) (.node
  (some 429) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 812) (.node (some
  1206) .nil .nil) .nil)))) (.node (some 156) (.node (some 223) (.node (some 299) (.node (some
  487) (.node (some 885) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 665) (.node (some
  1093) .nil .nil) .nil)) (.node (some 397) (.node (some 600) (.node (some 1014) .nil .nil) .nil)
  (.node (some 792) (.node (some 1179) .nil .nil) .nil))) (.node (some 261) (.node (some 362)
  (.node (some 536) (.node (some 948) .nil .nil) .nil) (.node (some 742) (.node (some 1153) .nil
  .nil) .nil)) (.node (some 445) (.node (some 639) (.node (some 1047) .nil .nil) .nil) (.node
  (some 846) (.node (some 1226) .nil .nil) .nil)))))))) (.node (some 12) (.node (some 20) (.node
  (some 36) (.node (some 50) (.node (some 102) (.node (some 168) (.node (some 271) (.node (some
  447) (.node (some 853) .nil .nil) (.node (some 1222) .nil .nil)) (.node (some 639) (.node (some
  1047) .nil .nil) .nil)) (.node (some 374) (.node (some 548) (.node (some 960) .nil .nil) .nil)
  (.node (some 754) (.node (some 1162) .nil .nil) .nil))) (.node (some 232) (.node (some 307)
  (.node (some 487) (.node (some 893) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 668)
  (.node (some 1098) .nil .nil) .nil)) (.node (some 409) (.node (some 600) (.node (some 1014) .nil
  .nil) .nil) (.node (some 795) (.node (some 1179) .nil .nil) .nil)))) (.node (some 132) (.node
  (some 193) (.node (some 287) (.node (some 476) (.node (some 873) .nil .nil) (.node (some 1241)
  .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 382) (.node
  (some 561) (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node (some 1168) .nil .nil)
  .nil))) (.node (some 239) (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil) .nil)
  (.node (some 690) (.node (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 617)
  (.node (some 1029) .nil .nil) .nil) (.node (some 824) (.node (some 1209) .nil .nil) .nil)))))
  (.node (some 70) (.node (some 117) (.node (some 181) (.node (some 272) (.node (some 458) (.node
  (some 858) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 648) (.node (some 1064) .nil
  .nil) .nil)) (.node (some 375) (.node (some 550) (.node (some 964) .nil .nil) .nil) (.node (some
  761) (.node (some 1166) .nil .nil) .nil))) (.node (some 236) (.node (some 323) (.node (some 514)
  (.node (some 898) .nil .nil) .nil) (.node (some 688) (.node (some 1111) .nil .nil) .nil)) (.node
  (some 419) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some
  1203) .nil .nil) .nil)))) (.node (some 136) (.node (some 203) (.node (some 299) (.node (some
  481) (.node (some 885) .nil .nil) (.node (some 1245) .nil .nil)) (.node (some 655) (.node (some
  1093) .nil .nil) .nil)) (.node (some 393) (.node (some 583) (.node (some 995) .nil .nil) .nil)
  (.node (some 789) (.node (some 1175) .nil .nil) .nil))) (.node (some 257) (.node (some 342)
  (.node (some 533) (.node (some 928) .nil .nil) .nil) (.node (some 722) (.node (some 1133) .nil
  .nil) .nil)) (.node (some 444) (.node (some 631) (.node (some 1036) .nil .nil) .nil) (.node
  (some 846) (.node (some 1215) .nil .nil) .nil)))))) (.node (some 50) (.node (some 54) (.node
  (some 117) (.node (some 181) (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil)
  (.node (some 1226) .nil .nil)) (.node (some 639) (.node (some 1048) .nil .nil) .nil)) (.node
  (some 374) (.node (some 547) (.node (some 960) .nil .nil) .nil) (.node (some 757) (.node (some
  1162) .nil .nil) .nil))) (.node (some 232) (.node (some 323) (.node (some 498) (.node (some 894)
  .nil .nil) .nil) (.node (some 673) (.node (some 1113) .nil .nil) .nil)) (.node (some 415) (.node
  (some 600) (.node (some 1014) .nil .nil) .nil) (.node (some 807) (.node (some 1187) .nil .nil)
  .nil)))) (.node (some 132) (.node (some 193) (.node (some 290) (.node (some 476) (.node (some
  876) .nil .nil) (.node (some 1241) .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil)
  .nil)) (.node (some 392) (.node (some 567) (.node (some 979) .nil .nil) .nil) (.node (some 773)
  (.node (some 1171) .nil .nil) .nil))) (.node (some 253) (.node (some 336) (.node (some 531)
  (.node (some 912) .nil .nil) .nil) (.node (some 706) (.node (some 1117) .nil .nil) .nil)) (.node
  (some 429) (.node (some 633) (.node (some 1032) .nil .nil) .nil) (.node (some 840) (.node (some
  1215) .nil .nil) .nil))))) (.node (some 86) (.node (some 119) (.node (some 186) (.node (some
  289) (.node (some 463) (.node (some 875) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some
  648) (.node (some 1080) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975)
  .nil .nil) .nil) (.node (some 771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239)
  (.node (some 327) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node
  (some 1116) .nil .nil) .nil)) (.node (some 427) (.node (some 607) (.node (some 1021) .nil .nil)
  .nil) (.node (some 808) (.node (some 1205) .nil .nil) .nil)))) (.node (some 152) (.node (some
  219) (.node (some 299) (.node (some 487) (.node (some 885) .nil .nil) (.node (some 1248) .nil
  .nil)) (.node (some 670) (.node (some 1093) .nil .nil) .nil)) (.node (some 393) (.node (some
  599) (.node (some 1011) .nil .nil) .nil) (.node (some 791) (.node (some 1179) .nil .nil) .nil)))
  (.node (some 261) (.node (some 358) (.node (some 533) (.node (some 944) .nil .nil) .nil) (.node
  (some 738) (.node (some 1149) .nil .nil) .nil)) (.node (some 443) (.node (some 635) (.node (some
  1047) .nil .nil) .nil) (.node (some 846) (.node (some 1222) .nil .nil) .nil))))))) (.node (some
  28) (.node (some 44) (.node (some 50) (.node (some 110) (.node (some 176) (.node (some 271)
  (.node (some 454) (.node (some 853) .nil .nil) (.node (some 1226) .nil .nil)) (.node (some 639)
  (.node (some 1047) .nil .nil) .nil)) (.node (some 374) (.node (some 546) (.node (some 964) .nil
  .nil) .nil) (.node (some 761) (.node (some 1158) .nil .nil) .nil))) (.node (some 232) (.node
  (some 315) (.node (some 490) (.node (some 898) .nil .nil) .nil) (.node (some 670) (.node (some
  1106) .nil .nil) .nil)) (.node (some 417) (.node (some 600) (.node (some 1014) .nil .nil) .nil)
  (.node (some 799) (.node (some 1179) .nil .nil) .nil)))) (.node (some 132) (.node (some 193)
  (.node (some 289) (.node (some 472) (.node (some 875) .nil .nil) (.node (some 1245) .nil .nil))
  (.node (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 384) (.node (some 561)
  (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node (some 1175) .nil .nil) .nil)))
  (.node (some 245) (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node
  (some 698) (.node (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 625) (.node (some
  1036) .nil .nil) .nil) (.node (some 832) (.node (some 1213) .nil .nil) .nil))))) (.node (some
  78) (.node (some 117) (.node (some 181) (.node (some 280) (.node (some 458) (.node (some 866)
  .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 644) (.node (some 1072) .nil .nil) .nil))
  (.node (some 382) (.node (some 558) (.node (some 970) .nil .nil) .nil) (.node (some 764) (.node
  (some 1166) .nil .nil) .nil))) (.node (some 239) (.node (some 327) (.node (some 522) (.node
  (some 903) .nil .nil) .nil) (.node (some 688) (.node (some 1113) .nil .nil) .nil)) (.node (some
  419) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1209)
  .nil .nil) .nil)))) (.node (some 144) (.node (some 211) (.node (some 299) (.node (some 487)
  (.node (some 885) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 663) (.node (some 1093)
  .nil .nil) .nil)) (.node (some 393) (.node (some 591) (.node (some 1003) .nil .nil) .nil) (.node
  (some 795) (.node (some 1178) .nil .nil) .nil))) (.node (some 259) (.node (some 350) (.node
  (some 533) (.node (some 936) .nil .nil) .nil) (.node (some 730) (.node (some 1141) .nil .nil)
  .nil)) (.node (some 442) (.node (some 633) (.node (some 1039) .nil .nil) .nil) (.node (some 846)
  (.node (some 1215) .nil .nil) .nil)))))) (.node (some 46) (.node (some 62) (.node (some 117)
  (.node (some 177) (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil) (.node (some
  1232) .nil .nil)) (.node (some 644) (.node (some 1056) .nil .nil) .nil)) (.node (some 374)
  (.node (some 550) (.node (some 964) .nil .nil) .nil) (.node (some 759) (.node (some 1162) .nil
  .nil) .nil))) (.node (some 232) (.node (some 327) (.node (some 506) (.node (some 898) .nil .nil)
  .nil) (.node (some 681) (.node (some 1109) .nil .nil) .nil)) (.node (some 416) (.node (some 607)
  (.node (some 1020) .nil .nil) .nil) (.node (some 807) (.node (some 1195) .nil .nil) .nil))))
  (.node (some 132) (.node (some 195) (.node (some 298) (.node (some 476) (.node (some 884) .nil
  .nil) (.node (some 1245) .nil .nil)) (.node (some 652) (.node (some 1089) .nil .nil) .nil))
  (.node (some 393) (.node (some 575) (.node (some 987) .nil .nil) .nil) (.node (some 781) (.node
  (some 1173) .nil .nil) .nil))) (.node (some 261) (.node (some 336) (.node (some 533) (.node
  (some 920) .nil .nil) .nil) (.node (some 714) (.node (some 1125) .nil .nil) .nil)) (.node (some
  436) (.node (some 629) (.node (some 1034) .nil .nil) .nil) (.node (some 846) (.node (some 1215)
  .nil .nil) .nil))))) (.node (some 94) (.node (some 127) (.node (some 193) (.node (some 285)
  (.node (some 471) (.node (some 871) .nil .nil) (.node (some 1233) .nil .nil)) (.node (some 648)
  (.node (some 1086) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975) .nil
  .nil) .nil) (.node (some 771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node
  (some 333) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node (some
  1117) .nil .nil) .nil)) (.node (some 429) (.node (some 609) (.node (some 1021) .nil .nil) .nil)
  (.node (some 816) (.node (some 1209) .nil .nil) .nil)))) (.node (some 160) (.node (some 227)
  (.node (some 299) (.node (some 487) (.node (some 885) .nil .nil) (.node (some 1248) .nil .nil))
  (.node (some 666) (.node (some 1093) .nil .nil) .nil)) (.node (some 401) (.node (some 600)
  (.node (some 1014) .nil .nil) .nil) (.node (some 795) (.node (some 1179) .nil .nil) .nil)))
  (.node (some 263) (.node (some 366) (.node (some 540) (.node (some 952) .nil .nil) .nil) (.node
  (some 746) (.node (some 1157) .nil .nil) .nil)) (.node (some 447) (.node (some 639) (.node (some
  1047) .nil .nil) .nil) (.node (some 849) (.node (some 1226) .nil .nil) .nil))))))))) (.node
  (some 6) (.node (some 10) (.node (some 18) (.node (some 34) (.node (some 48) (.node (some 100)
  (.node (some 166) (.node (some 269) (.node (some 447) (.node (some 853) .nil .nil) (.node (some
  1222) .nil .nil)) (.node (some 639) (.node (some 1047) .nil .nil) .nil)) (.node (some 372)
  (.node (some 546) (.node (some 958) .nil .nil) .nil) (.node (some 752) (.node (some 1162) .nil
  .nil) .nil))) (.node (some 232) (.node (some 305) (.node (some 487) (.node (some 891) .nil .nil)
  (.node (some 1248) .nil .nil)) (.node (some 668) (.node (some 1096) .nil .nil) .nil)) (.node
  (some 407) (.node (some 600) (.node (some 1014) .nil .nil) .nil) (.node (some 795) (.node (some
  1179) .nil .nil) .nil)))) (.node (some 132) (.node (some 193) (.node (some 285) (.node (some
  476) (.node (some 871) .nil .nil) (.node (some 1239) .nil .nil)) (.node (some 652) (.node (some
  1086) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975) .nil .nil) .nil)
  (.node (some 771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node (some 336)
  (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node (some 1117) .nil
  .nil) .nil)) (.node (some 429) (.node (some 615) (.node (some 1027) .nil .nil) .nil) (.node
  (some 822) (.node (some 1209) .nil .nil) .nil))))) (.node (some 68) (.node (some 117) (.node
  (some 179) (.node (some 271) (.node (some 458) (.node (some 856) .nil .nil) (.node (some 1232)
  .nil .nil)) (.node (some 648) (.node (some 1062) .nil .nil) .nil)) (.node (some 374) (.node
  (some 550) (.node (some 964) .nil .nil) .nil) (.node (some 761) (.node (some 1165) .nil .nil)
  .nil))) (.node (some 234) (.node (some 323) (.node (some 512) (.node (some 898) .nil .nil) .nil)
  (.node (some 687) (.node (some 1111) .nil .nil) .nil)) (.node (some 419) (.node (some 607)
  (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1201) .nil .nil) .nil))))
  (.node (some 134) (.node (some 201) (.node (some 299) (.node (some 479) (.node (some 885) .nil
  .nil) (.node (some 1245) .nil .nil)) (.node (some 653) (.node (some 1093) .nil .nil) .nil))
  (.node (some 393) (.node (some 581) (.node (some 993) .nil .nil) .nil) (.node (some 787) (.node
  (some 1175) .nil .nil) .nil))) (.node (some 257) (.node (some 340) (.node (some 533) (.node
  (some 926) .nil .nil) .nil) (.node (some 720) (.node (some 1131) .nil .nil) .nil)) (.node (some
  442) (.node (some 630) (.node (some 1036) .nil .nil) .nil) (.node (some 846) (.node (some 1215)
  .nil .nil) .nil)))))) (.node (some 50) (.node (some 52) (.node (some 116) (.node (some 181)
  (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil) (.node (some 1226) .nil .nil))
  (.node (some 639) (.node (some 1047) .nil .nil) .nil)) (.node (some 374) (.node (some 546)
  (.node (some 960) .nil .nil) .nil) (.node (some 757) (.node (some 1160) .nil .nil) .nil)))
  (.node (some 232) (.node (some 321) (.node (some 496) (.node (some 894) .nil .nil) .nil) (.node
  (some 671) (.node (some 1113) .nil .nil) .nil)) (.node (some 419) (.node (some 600) (.node (some
  1014) .nil .nil) .nil) (.node (some 805) (.node (some 1185) .nil .nil) .nil)))) (.node (some
  132) (.node (some 193) (.node (some 289) (.node (some 474) (.node (some 875) .nil .nil) (.node
  (some 1241) .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 390)
  (.node (some 565) (.node (some 977) .nil .nil) .nil) (.node (some 771) (.node (some 1171) .nil
  .nil) .nil))) (.node (some 251) (.node (some 336) (.node (some 529) (.node (some 910) .nil .nil)
  .nil) (.node (some 704) (.node (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 631)
  (.node (some 1032) .nil .nil) .nil) (.node (some 838) (.node (some 1215) .nil .nil) .nil)))))
  (.node (some 84) (.node (some 117) (.node (some 184) (.node (some 286) (.node (some 461) (.node
  (some 872) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 648) (.node (some 1078) .nil
  .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975) .nil .nil) .nil) (.node (some
  770) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node (some 327) (.node (some 526)
  (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node (some 1114) .nil .nil) .nil)) (.node
  (some 425) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some
  1205) .nil .nil) .nil)))) (.node (some 150) (.node (some 217) (.node (some 299) (.node (some
  487) (.node (some 885) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 670) (.node (some
  1093) .nil .nil) .nil)) (.node (some 393) (.node (some 597) (.node (some 1009) .nil .nil) .nil)
  (.node (some 791) (.node (some 1179) .nil .nil) .nil))) (.node (some 261) (.node (some 356)
  (.node (some 533) (.node (some 942) .nil .nil) .nil) (.node (some 736) (.node (some 1147) .nil
  .nil) .nil)) (.node (some 443) (.node (some 633) (.node (some 1045) .nil .nil) .nil) (.node
  (some 846) (.node (some 1220) .nil .nil) .nil))))))) (.node (some 26) (.node (some 42) (.node
  (some 50) (.node (some 108) (.node (some 174) (.node (some 271) (.node (some 452) (.node (some
  853) .nil .nil) (.node (some 1226) .nil .nil)) (.node (some 639) (.node (some 1047) .nil .nil)
  .nil)) (.node (some 374) (.node (some 550) (.node (some 964) .nil .nil) .nil) (.node (some 761)
  (.node (some 1158) .nil .nil) .nil))) (.node (some 232) (.node (some 313) (.node (some 488)
  (.node (some 898) .nil .nil) (.node (some 1250) .nil .nil)) (.node (some 670) (.node (some 1104)
  .nil .nil) .nil)) (.node (some 415) (.node (some 600) (.node (some 1014) .nil .nil) .nil) (.node
  (some 797) (.node (some 1179) .nil .nil) .nil)))) (.node (some 132) (.node (some 193) (.node
  (some 289) (.node (some 472) (.node (some 875) .nil .nil) (.node (some 1245) .nil .nil)) (.node
  (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some
  975) .nil .nil) .nil) (.node (some 771) (.node (some 1175) .nil .nil) .nil))) (.node (some 243)
  (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 696) (.node
  (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 623) (.node (some 1036) .nil .nil)
  .nil) (.node (some 830) (.node (some 1211) .nil .nil) .nil))))) (.node (some 76) (.node (some
  117) (.node (some 181) (.node (some 278) (.node (some 458) (.node (some 864) .nil .nil) (.node
  (some 1232) .nil .nil)) (.node (some 644) (.node (some 1070) .nil .nil) .nil)) (.node (some 381)
  (.node (some 556) (.node (some 968) .nil .nil) .nil) (.node (some 762) (.node (some 1166) .nil
  .nil) .nil))) (.node (some 239) (.node (some 327) (.node (some 520) (.node (some 901) .nil .nil)
  .nil) (.node (some 688) (.node (some 1113) .nil .nil) .nil)) (.node (some 419) (.node (some 607)
  (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1209) .nil .nil) .nil))))
  (.node (some 142) (.node (some 209) (.node (some 299) (.node (some 487) (.node (some 885) .nil
  .nil) (.node (some 1248) .nil .nil)) (.node (some 661) (.node (some 1093) .nil .nil) .nil))
  (.node (some 393) (.node (some 589) (.node (some 1001) .nil .nil) .nil) (.node (some 795) (.node
  (some 1176) .nil .nil) .nil))) (.node (some 258) (.node (some 348) (.node (some 533) (.node
  (some 934) .nil .nil) .nil) (.node (some 728) (.node (some 1139) .nil .nil) .nil)) (.node (some
  447) (.node (some 633) (.node (some 1037) .nil .nil) .nil) (.node (some 846) (.node (some 1215)
  .nil .nil) .nil)))))) (.node (some 46) (.node (some 60) (.node (some 117) (.node (some 177)
  (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil) (.node (some 1230) .nil .nil))
  (.node (some 642) (.node (some 1054) .nil .nil) .nil)) (.node (some 374) (.node (some 550)
  (.node (some 964) .nil .nil) .nil) (.node (some 759) (.node (some 1162) .nil .nil) .nil)))
  (.node (some 232) (.node (some 327) (.node (some 504) (.node (some 896) .nil .nil) .nil) (.node
  (some 679) (.node (some 1109) .nil .nil) .nil)) (.node (some 415) (.node (some 606) (.node (some
  1018) .nil .nil) .nil) (.node (some 807) (.node (some 1193) .nil .nil) .nil)))) (.node (some
  132) (.node (some 193) (.node (some 296) (.node (some 476) (.node (some 882) .nil .nil) (.node
  (some 1245) .nil .nil)) (.node (some 652) (.node (some 1087) .nil .nil) .nil)) (.node (some 393)
  (.node (some 573) (.node (some 985) .nil .nil) .nil) (.node (some 779) (.node (some 1173) .nil
  .nil) .nil))) (.node (some 259) (.node (some 336) (.node (some 533) (.node (some 918) .nil .nil)
  .nil) (.node (some 712) (.node (some 1123) .nil .nil) .nil)) (.node (some 434) (.node (some 629)
  (.node (some 1034) .nil .nil) .nil) (.node (some 846) (.node (some 1215) .nil .nil) .nil)))))
  (.node (some 92) (.node (some 125) (.node (some 192) (.node (some 284) (.node (some 469) (.node
  (some 870) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 648) (.node (some 1086) .nil
  .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975) .nil .nil) .nil) (.node (some
  771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node (some 331) (.node (some 526)
  (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node (some 1117) .nil .nil) .nil)) (.node
  (some 429) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 814) (.node (some
  1207) .nil .nil) .nil)))) (.node (some 158) (.node (some 225) (.node (some 299) (.node (some
  487) (.node (some 885) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 666) (.node (some
  1093) .nil .nil) .nil)) (.node (some 399) (.node (some 600) (.node (some 1014) .nil .nil) .nil)
  (.node (some 793) (.node (some 1179) .nil .nil) .nil))) (.node (some 261) (.node (some 364)
  (.node (some 538) (.node (some 950) .nil .nil) .nil) (.node (some 744) (.node (some 1155) .nil
  .nil) .nil)) (.node (some 447) (.node (some 639) (.node (some 1047) .nil .nil) .nil) (.node
  (some 847) (.node (some 1226) .nil .nil) .nil)))))))) (.node (some 14) (.node (some 22) (.node
  (some 38) (.node (some 50) (.node (some 104) (.node (some 170) (.node (some 271) (.node (some
  448) (.node (some 853) .nil .nil) (.node (some 1223) .nil .nil)) (.node (some 639) (.node (some
  1047) .nil .nil) .nil)) (.node (some 374) (.node (some 550) (.node (some 962) .nil .nil) .nil)
  (.node (some 756) (.node (some 1157) .nil .nil) .nil))) (.node (some 232) (.node (some 309)
  (.node (some 487) (.node (some 895) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 670)
  (.node (some 1100) .nil .nil) .nil)) (.node (some 411) (.node (some 600) (.node (some 1014) .nil
  .nil) .nil) (.node (some 795) (.node (some 1179) .nil .nil) .nil)))) (.node (some 132) (.node
  (some 193) (.node (some 287) (.node (some 471) (.node (some 873) .nil .nil) (.node (some 1243)
  .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 382) (.node
  (some 561) (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node (some 1170) .nil .nil)
  .nil))) (.node (some 239) (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil) .nil)
  (.node (some 692) (.node (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 619)
  (.node (some 1031) .nil .nil) .nil) (.node (some 826) (.node (some 1209) .nil .nil) .nil)))))
  (.node (some 72) (.node (some 117) (.node (some 181) (.node (some 274) (.node (some 458) (.node
  (some 860) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 644) (.node (some 1066) .nil
  .nil) .nil)) (.node (some 377) (.node (some 552) (.node (some 964) .nil .nil) .nil) (.node (some
  761) (.node (some 1166) .nil .nil) .nil))) (.node (some 238) (.node (some 324) (.node (some 516)
  (.node (some 898) .nil .nil) .nil) (.node (some 688) (.node (some 1113) .nil .nil) .nil)) (.node
  (some 419) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some
  1205) .nil .nil) .nil)))) (.node (some 138) (.node (some 205) (.node (some 299) (.node (some
  483) (.node (some 885) .nil .nil) (.node (some 1245) .nil .nil)) (.node (some 657) (.node (some
  1093) .nil .nil) .nil)) (.node (some 393) (.node (some 585) (.node (some 997) .nil .nil) .nil)
  (.node (some 791) (.node (some 1175) .nil .nil) .nil))) (.node (some 257) (.node (some 344)
  (.node (some 533) (.node (some 930) .nil .nil) .nil) (.node (some 724) (.node (some 1135) .nil
  .nil) .nil)) (.node (some 447) (.node (some 633) (.node (some 1036) .nil .nil) .nil) (.node
  (some 846) (.node (some 1215) .nil .nil) .nil)))))) (.node (some 50) (.node (some 56) (.node
  (some 117) (.node (some 176) (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil)
  (.node (some 1226) .nil .nil)) (.node (some 639) (.node (some 1050) .nil .nil) .nil)) (.node
  (some 374) (.node (some 548) (.node (some 961) .nil .nil) .nil) (.node (some 757) (.node (some
  1162) .nil .nil) .nil))) (.node (some 232) (.node (some 325) (.node (some 500) (.node (some 894)
  .nil .nil) .nil) (.node (some 675) (.node (some 1113) .nil .nil) .nil)) (.node (some 415) (.node
  (some 602) (.node (some 1014) .nil .nil) .nil) (.node (some 807) (.node (some 1189) .nil .nil)
  .nil)))) (.node (some 132) (.node (some 193) (.node (some 292) (.node (some 476) (.node (some
  878) .nil .nil) (.node (some 1242) .nil .nil)) (.node (some 652) (.node (some 1086) .nil .nil)
  .nil)) (.node (some 393) (.node (some 569) (.node (some 981) .nil .nil) .nil) (.node (some 775)
  (.node (some 1171) .nil .nil) .nil))) (.node (some 255) (.node (some 336) (.node (some 533)
  (.node (some 914) .nil .nil) .nil) (.node (some 708) (.node (some 1119) .nil .nil) .nil)) (.node
  (some 430) (.node (some 633) (.node (some 1032) .nil .nil) .nil) (.node (some 842) (.node (some
  1215) .nil .nil) .nil))))) (.node (some 88) (.node (some 121) (.node (some 188) (.node (some
  289) (.node (some 465) (.node (some 875) .nil .nil) (.node (some 1232) .nil .nil)) (.node (some
  648) (.node (some 1082) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975)
  .nil .nil) .nil) (.node (some 771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239)
  (.node (some 327) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node
  (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 607) (.node (some 1021) .nil .nil)
  .nil) (.node (some 810) (.node (some 1205) .nil .nil) .nil)))) (.node (some 154) (.node (some
  221) (.node (some 299) (.node (some 487) (.node (some 885) .nil .nil) (.node (some 1248) .nil
  .nil)) (.node (some 670) (.node (some 1093) .nil .nil) .nil)) (.node (some 395) (.node (some
  600) (.node (some 1013) .nil .nil) .nil) (.node (some 791) (.node (some 1179) .nil .nil) .nil)))
  (.node (some 261) (.node (some 360) (.node (some 534) (.node (some 946) .nil .nil) .nil) (.node
  (some 740) (.node (some 1151) .nil .nil) .nil)) (.node (some 445) (.node (some 637) (.node (some
  1047) .nil .nil) .nil) (.node (some 846) (.node (some 1224) .nil .nil) .nil))))))) (.node (some
  30) (.node (some 46) (.node (some 50) (.node (some 112) (.node (some 178) (.node (some 271)
  (.node (some 456) (.node (some 853) .nil .nil) (.node (some 1226) .nil .nil)) (.node (some 639)
  (.node (some 1047) .nil .nil) .nil)) (.node (some 374) (.node (some 546) (.node (some 960) .nil
  .nil) .nil) (.node (some 761) (.node (some 1158) .nil .nil) .nil))) (.node (some 232) (.node
  (some 317) (.node (some 492) (.node (some 893) .nil .nil) .nil) (.node (some 670) (.node (some
  1108) .nil .nil) .nil)) (.node (some 419) (.node (some 600) (.node (some 1014) .nil .nil) .nil)
  (.node (some 801) (.node (some 1181) .nil .nil) .nil)))) (.node (some 132) (.node (some 193)
  (.node (some 289) (.node (some 472) (.node (some 875) .nil .nil) (.node (some 1241) .nil .nil))
  (.node (some 652) (.node (some 1086) .nil .nil) .nil)) (.node (some 386) (.node (some 561)
  (.node (some 975) .nil .nil) .nil) (.node (some 771) (.node (some 1175) .nil .nil) .nil)))
  (.node (some 247) (.node (some 336) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node
  (some 700) (.node (some 1117) .nil .nil) .nil)) (.node (some 429) (.node (some 627) (.node (some
  1036) .nil .nil) .nil) (.node (some 834) (.node (some 1215) .nil .nil) .nil))))) (.node (some
  80) (.node (some 117) (.node (some 181) (.node (some 282) (.node (some 458) (.node (some 868)
  .nil .nil) (.node (some 1232) .nil .nil)) (.node (some 645) (.node (some 1074) .nil .nil) .nil))
  (.node (some 382) (.node (some 560) (.node (some 972) .nil .nil) .nil) (.node (some 766) (.node
  (some 1166) .nil .nil) .nil))) (.node (some 239) (.node (some 327) (.node (some 524) (.node
  (some 905) .nil .nil) .nil) (.node (some 688) (.node (some 1113) .nil .nil) .nil)) (.node (some
  421) (.node (some 607) (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1209)
  .nil .nil) .nil)))) (.node (some 146) (.node (some 213) (.node (some 299) (.node (some 487)
  (.node (some 885) .nil .nil) (.node (some 1248) .nil .nil)) (.node (some 665) (.node (some 1093)
  .nil .nil) .nil)) (.node (some 393) (.node (some 593) (.node (some 1005) .nil .nil) .nil) (.node
  (some 795) (.node (some 1179) .nil .nil) .nil))) (.node (some 261) (.node (some 352) (.node
  (some 533) (.node (some 938) .nil .nil) .nil) (.node (some 732) (.node (some 1143) .nil .nil)
  .nil)) (.node (some 443) (.node (some 633) (.node (some 1041) .nil .nil) .nil) (.node (some 846)
  (.node (some 1216) .nil .nil) .nil)))))) (.node (some 46) (.node (some 64) (.node (some 117)
  (.node (some 177) (.node (some 271) (.node (some 458) (.node (some 853) .nil .nil) (.node (some
  1232) .nil .nil)) (.node (some 646) (.node (some 1058) .nil .nil) .nil)) (.node (some 374)
  (.node (some 550) (.node (some 964) .nil .nil) .nil) (.node (some 761) (.node (some 1162) .nil
  .nil) .nil))) (.node (some 232) (.node (some 323) (.node (some 508) (.node (some 898) .nil .nil)
  .nil) (.node (some 683) (.node (some 1109) .nil .nil) .nil)) (.node (some 417) (.node (some 607)
  (.node (some 1021) .nil .nil) .nil) (.node (some 807) (.node (some 1197) .nil .nil) .nil))))
  (.node (some 132) (.node (some 197) (.node (some 299) (.node (some 476) (.node (some 885) .nil
  .nil) (.node (some 1245) .nil .nil)) (.node (some 652) (.node (some 1091) .nil .nil) .nil))
  (.node (some 393) (.node (some 577) (.node (some 989) .nil .nil) .nil) (.node (some 783) (.node
  (some 1175) .nil .nil) .nil))) (.node (some 261) (.node (some 336) (.node (some 533) (.node
  (some 922) .nil .nil) .nil) (.node (some 716) (.node (some 1127) .nil .nil) .nil)) (.node (some
  438) (.node (some 629) (.node (some 1036) .nil .nil) .nil) (.node (some 846) (.node (some 1215)
  .nil .nil) .nil))))) (.node (some 96) (.node (some 129) (.node (some 193) (.node (some 285)
  (.node (some 473) (.node (some 871) .nil .nil) (.node (some 1235) .nil .nil)) (.node (some 648)
  (.node (some 1086) .nil .nil) .nil)) (.node (some 382) (.node (some 561) (.node (some 975) .nil
  .nil) .nil) (.node (some 771) (.node (some 1166) .nil .nil) .nil))) (.node (some 239) (.node
  (some 335) (.node (some 526) (.node (some 909) .nil .nil) .nil) (.node (some 688) (.node (some
  1117) .nil .nil) .nil)) (.node (some 429) (.node (some 611) (.node (some 1023) .nil .nil) .nil)
  (.node (some 818) (.node (some 1209) .nil .nil) .nil)))) (.node (some 162) (.node (some 229)
  (.node (some 301) (.node (some 487) (.node (some 887) .nil .nil) (.node (some 1248) .nil .nil))
  (.node (some 666) (.node (some 1093) .nil .nil) .nil)) (.node (some 403) (.node (some 600)
  (.node (some 1014) .nil .nil) .nil) (.node (some 795) (.node (some 1179) .nil .nil) .nil)))
  (.node (some 265) (.node (some 368) (.node (some 542) (.node (some 954) .nil .nil) .nil) (.node
  (some 748) (.node (some 1159) .nil .nil) .nil)) (.node (some 447) (.node (some 639) (.node (some
  1047) .nil .nil) .nil) (.node (some 851) (.node (some 1222) .nil .nil) .nil)))))))))))

set_option maxRecDepth 100000 in
theorem phiT_ok : phiT.holds 0 phiTable = true := by decide +kernel

theorem phiTable_length : phiTable.length = 3211 := by decide +kernel

/-- `rmap` with its pc map read from the trie: the same map
(`rmap_eq`), for the kernel's evaluation only. -/
def rmapF : RMap :=
  { keepW := rmap.keepW, keepL := rmap.keepL, φ := fun p => (phiT.idx 3211 p).getD 1251 }

theorem rmap_eq : rmap = rmapF := by
  show RMap.mk rmap.keepW rmap.keepL rmap.φ = _
  unfold rmapF
  congr 1
  funext p
  rw [Tr.idx_eq phiT_ok phiTable_length]
  rfl

/-- The concrete program as a literal, so the check below reads it
rather than compiling it at every instruction. -/
def progCL : List Instr :=
  [
    .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
    .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
    .br .tt 3211,   -- 2
    .choose "op" (.lit 13),   -- 3
    .br (.eq (.var "op") (.lit 0)) 39,   -- 4
    .br (.eq (.var "tab") (.lit 0)) 38,   -- 5
    .assign "nt" (.lit 0),   -- 6
    .choose "ns" (.lit 5),   -- 7
    .br (.ne (.var "ns") (.lit 0)) 21,   -- 8
    .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 9
    .br (.eq (.var "sk") (.lit 0)) 19,   -- 10
    .assign "j" (.lit 0),   -- 11
    .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 18,   -- 12
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 13
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 14
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 15
    .assign "j" (.add (.var "j") (.lit 1)),   -- 16
    .jmp 12,   -- 17
    .jmp 20,   -- 18
    .assign "ns" (.lit 0),   -- 19
    .jmp 21,   -- 20
    .br (.ne (.var "ns") (.lit 0)) 36,   -- 21
    .choose "nt" (.lit 4),   -- 22
    .br (.ne (.var "nt") (.lit 0)) 32,   -- 23
    .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 24
    .br (.eq (.var "ok") (.lit 0)) 30,   -- 25
    .store (Ref.at "cap" (.var "nt")) (.sym "FD_SMALL" 64),   -- 26
    .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 27
    .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 28
    .jmp 31,   -- 29
    .assign "nt" (.lit 0),   -- 30
    .jmp 32,   -- 31
    .br (.eq (.var "nt") (.lit 0)) 35,   -- 32
    .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 33
    .jmp 35,   -- 34
    .jmp 36,   -- 35
    .assign "tab" (.var "nt"),   -- 36
    .jmp 38,   -- 37
    .jmp 1740,   -- 38
    .br (.eq (.var "op") (.lit 1)) 232,   -- 39
    .br (.ne (.var "tab") (.lit 0)) 231,   -- 40
    .assign "src" (.var "tab"),   -- 41
    .assign "l" (.var "src"),   -- 42
    .assign "me" .cpu,   -- 43
    .load "self" (Ref.at "current" (.var "me")),   -- 44
    .br .tt 81,   -- 45
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 46
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 50,   -- 47
    .jmp 81,   -- 48
    .jmp 50,   -- 49
    .load "st" (Ref.at "state" (.var "old")),   -- 50
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 54,   -- 51
    .prim "pause",   -- 52
    .jmp 80,   -- 53
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 54
    .prim "preempt_disable",   -- 55
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 56
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 57
    .br (.ne (.var "sv") (.var "tk")) 62,   -- 58
    .prim "pause",   -- 59
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 60
    .jmp 58,   -- 61
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 62
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 63
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 69,   -- 64
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 65
    .prim "preempt_enable",   -- 66
    .jmp 81,   -- 67
    .jmp 80,   -- 68
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 69
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 70
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 71
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 72
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 73
    .load "st2" (Ref.at "state" (.var "self")),   -- 74
    .br (.eq (.var "st2") (.lit 0)) 79,   -- 75
    .prim "pause",   -- 76
    .load "st2" (Ref.at "state" (.var "self")),   -- 77
    .jmp 75,   -- 78
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 79
    .jmp 45,   -- 80
    .load "sl" (Ref.at "stor" (.var "src")),   -- 81
    .load "n" (Ref.at "cap" (.var "src")),   -- 82
    .br (.lt (.sym "FD_SMALL" 64) (.var "n")) 115,   -- 83
    .assign "nt" (.lit 0),   -- 84
    .choose "ns" (.lit 5),   -- 85
    .br (.ne (.var "ns") (.lit 0)) 99,   -- 86
    .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 87
    .br (.eq (.var "sk") (.lit 0)) 97,   -- 88
    .assign "j" (.lit 0),   -- 89
    .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 96,   -- 90
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 91
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 92
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 93
    .assign "j" (.add (.var "j") (.lit 1)),   -- 94
    .jmp 90,   -- 95
    .jmp 98,   -- 96
    .assign "ns" (.lit 0),   -- 97
    .jmp 99,   -- 98
    .br (.ne (.var "ns") (.lit 0)) 114,   -- 99
    .choose "nt" (.lit 4),   -- 100
    .br (.ne (.var "nt") (.lit 0)) 110,   -- 101
    .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 102
    .br (.eq (.var "ok") (.lit 0)) 108,   -- 103
    .store (Ref.at "cap" (.var "nt")) (.sym "FD_MAX" 1024),   -- 104
    .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 105
    .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 106
    .jmp 109,   -- 107
    .assign "nt" (.lit 0),   -- 108
    .jmp 110,   -- 109
    .br (.eq (.var "nt") (.lit 0)) 113,   -- 110
    .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 111
    .jmp 113,   -- 112
    .jmp 114,   -- 113
    .jmp 145,   -- 114
    .assign "nt" (.lit 0),   -- 115
    .choose "ns" (.lit 5),   -- 116
    .br (.ne (.var "ns") (.lit 0)) 130,   -- 117
    .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 118
    .br (.eq (.var "sk") (.lit 0)) 128,   -- 119
    .assign "j" (.lit 0),   -- 120
    .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 127,   -- 121
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 122
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 123
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 124
    .assign "j" (.add (.var "j") (.lit 1)),   -- 125
    .jmp 121,   -- 126
    .jmp 129,   -- 127
    .assign "ns" (.lit 0),   -- 128
    .jmp 130,   -- 129
    .br (.ne (.var "ns") (.lit 0)) 145,   -- 130
    .choose "nt" (.lit 4),   -- 131
    .br (.ne (.var "nt") (.lit 0)) 141,   -- 132
    .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 133
    .br (.eq (.var "ok") (.lit 0)) 139,   -- 134
    .store (Ref.at "cap" (.var "nt")) (.sym "FD_SMALL" 64),   -- 135
    .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 136
    .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 137
    .jmp 140,   -- 138
    .assign "nt" (.lit 0),   -- 139
    .jmp 141,   -- 140
    .br (.eq (.var "nt") (.lit 0)) 144,   -- 141
    .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 142
    .jmp 144,   -- 143
    .jmp 145,   -- 144
    .br (.eq (.var "nt") (.sym "NULL" 0)) 180,   -- 145
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 146
    .load "w" (Ref.at "waiters" (.var "l")),   -- 147
    .br (.eq (.var "w") (.lit 0)) 151,   -- 148
    .jmp 178,   -- 149
    .jmp 151,   -- 150
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 151
    .prim "preempt_disable",   -- 152
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 153
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 154
    .br (.ne (.var "sv") (.var "tk")) 159,   -- 155
    .prim "pause",   -- 156
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 157
    .jmp 155,   -- 158
    .choose "more" (.lit 2),   -- 159
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 160
    .br (.eq (.var "cnt") (.lit 0)) 163,   -- 161
    .jmp 173,   -- 162
    .choose "t" (.lit 9),   -- 163
    .load "m" (Ref.at "onts" (.var "t")),   -- 164
    .br (.ne (.var "m") (.var "l")) 169,   -- 165
    .choose "t" (.lit 9),   -- 166
    .load "m" (Ref.at "onts" (.var "t")),   -- 167
    .jmp 165,   -- 168
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 169
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 170
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 171
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 172
    .br (.eq (.var "more") (.lit 0)) 176,   -- 173
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 174
    .jmp 176,   -- 175
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 176
    .prim "preempt_enable",   -- 177
    .jmp 224,   -- 178
    .jmp 180,   -- 179
    .load "nsl" (Ref.at "stor" (.var "nt")),   -- 180
    .assign "i" (.lit 0),   -- 181
    .br (.lt (.var "i") (.var "n")) 192,   -- 182
    .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 183
    .br (.ne (.var "f") (.sym "NULL" 0)) 188,   -- 184
    .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 185
    .store (Ref.at "pslot" (.add (.mul (.var "nsl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 186
    .jmp 188,   -- 187
    .load "e" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 188
    .store (Ref.at "pclx" (.add (.mul (.var "nsl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "e"),   -- 189
    .assign "i" (.add (.var "i") (.lit 1)),   -- 190
    .jmp 182,   -- 191
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 192
    .load "w" (Ref.at "waiters" (.var "l")),   -- 193
    .br (.eq (.var "w") (.lit 0)) 197,   -- 194
    .jmp 224,   -- 195
    .jmp 197,   -- 196
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 197
    .prim "preempt_disable",   -- 198
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 199
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 200
    .br (.ne (.var "sv") (.var "tk")) 205,   -- 201
    .prim "pause",   -- 202
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 203
    .jmp 201,   -- 204
    .choose "more" (.lit 2),   -- 205
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 206
    .br (.eq (.var "cnt") (.lit 0)) 209,   -- 207
    .jmp 219,   -- 208
    .choose "t" (.lit 9),   -- 209
    .load "m" (Ref.at "onts" (.var "t")),   -- 210
    .br (.ne (.var "m") (.var "l")) 215,   -- 211
    .choose "t" (.lit 9),   -- 212
    .load "m" (Ref.at "onts" (.var "t")),   -- 213
    .jmp 211,   -- 214
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 215
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 216
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 217
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 218
    .br (.eq (.var "more") (.lit 0)) 222,   -- 219
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 220
    .jmp 222,   -- 221
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 222
    .prim "preempt_enable",   -- 223
    .br (.ne (.var "nt") (.lit 0)) 230,   -- 224
    .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 225
    .br (.ne (.var "bx") (.lit 0)) 229,   -- 226
    .assign "pt" (.var "nt"),   -- 227
    .jmp 229,   -- 228
    .jmp 230,   -- 229
    .jmp 231,   -- 230
    .jmp 1740,   -- 231
    .br (.eq (.var "op") (.lit 2)) 242,   -- 232
    .br (.ne (.var "tab") (.lit 0)) 241,   -- 233
    .assign "fdt" (.var "tab"),   -- 234
    .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 235
    .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 236
    .br (.ne (.var "bx") (.lit 0)) 240,   -- 237
    .assign "pt" (.var "tab"),   -- 238
    .jmp 240,   -- 239
    .jmp 241,   -- 240
    .jmp 1740,   -- 241
    .br (.eq (.var "op") (.lit 3)) 247,   -- 242
    .br (.eq (.var "tab") (.lit 0)) 246,   -- 243
    .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 244
    .jmp 246,   -- 245
    .jmp 1740,   -- 246
    .br (.eq (.var "op") (.lit 4)) 253,   -- 247
    .br (.ne (.var "tab") (.lit 0)) 252,   -- 248
    .assign "pt" (.var "tab"),   -- 249
    .assign "tab" (.lit 0),   -- 250
    .jmp 252,   -- 251
    .jmp 1740,   -- 252
    .br (.eq (.var "op") (.lit 5)) 462,   -- 253
    .br (.ne (.var "tab") (.lit 0)) 461,   -- 254
    .choose "nf" (.lit 3),   -- 255
    .assign "nf" (.add (.var "nf") (.lit 1)),   -- 256
    .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 257
    .br (.eq (.var "ok") (.lit 0)) 460,   -- 258
    .assign "fdt" (.var "tab"),   -- 259
    .assign "f" (.var "nf"),   -- 260
    .choose "cloexec" (.lit 2),   -- 261
    .choose "minfd" (.lit 1025),   -- 262
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 263
    .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 455,   -- 264
    .assign "l" (.var "fdt"),   -- 265
    .assign "me" .cpu,   -- 266
    .load "self" (Ref.at "current" (.var "me")),   -- 267
    .br .tt 304,   -- 268
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 269
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 273,   -- 270
    .jmp 304,   -- 271
    .jmp 273,   -- 272
    .load "st" (Ref.at "state" (.var "old")),   -- 273
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 277,   -- 274
    .prim "pause",   -- 275
    .jmp 303,   -- 276
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 277
    .prim "preempt_disable",   -- 278
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 279
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 280
    .br (.ne (.var "sv") (.var "tk")) 285,   -- 281
    .prim "pause",   -- 282
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 283
    .jmp 281,   -- 284
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 285
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 286
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 292,   -- 287
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 288
    .prim "preempt_enable",   -- 289
    .jmp 304,   -- 290
    .jmp 303,   -- 291
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 292
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 293
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 294
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 295
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 296
    .load "st2" (Ref.at "state" (.var "self")),   -- 297
    .br (.eq (.var "st2") (.lit 0)) 302,   -- 298
    .prim "pause",   -- 299
    .load "st2" (Ref.at "state" (.var "self")),   -- 300
    .jmp 298,   -- 301
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 302
    .jmp 268,   -- 303
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 304
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 305
    .assign "i" (.var "minfd"),   -- 306
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 422,   -- 307
    .br (.lt (.var "i") (.var "n")) 351,   -- 308
    .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 309
    .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 310
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 349,   -- 311
    .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 312
    .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 313
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 314
    .load "w" (Ref.at "waiters" (.var "l")),   -- 315
    .br (.eq (.var "w") (.lit 0)) 319,   -- 316
    .jmp 346,   -- 317
    .jmp 319,   -- 318
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 319
    .prim "preempt_disable",   -- 320
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 321
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 322
    .br (.ne (.var "sv") (.var "tk")) 327,   -- 323
    .prim "pause",   -- 324
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 325
    .jmp 323,   -- 326
    .choose "more" (.lit 2),   -- 327
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 328
    .br (.eq (.var "cnt") (.lit 0)) 331,   -- 329
    .jmp 341,   -- 330
    .choose "t" (.lit 9),   -- 331
    .load "m" (Ref.at "onts" (.var "t")),   -- 332
    .br (.ne (.var "m") (.var "l")) 337,   -- 333
    .choose "t" (.lit 9),   -- 334
    .load "m" (Ref.at "onts" (.var "t")),   -- 335
    .jmp 333,   -- 336
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 337
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 338
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 339
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 340
    .br (.eq (.var "more") (.lit 0)) 344,   -- 341
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 342
    .jmp 344,   -- 343
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 344
    .prim "preempt_enable",   -- 345
    .assign "r" (.var "i"),   -- 346
    .jmp 456,   -- 347
    .jmp 349,   -- 348
    .assign "i" (.add (.var "i") (.lit 1)),   -- 349
    .jmp 421,   -- 350
    .assign "gr" (.lit 0),   -- 351
    .choose "ns" (.lit 5),   -- 352
    .br (.ne (.var "ns") (.lit 0)) 366,   -- 353
    .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 354
    .br (.eq (.var "sk") (.lit 0)) 364,   -- 355
    .assign "j" (.lit 0),   -- 356
    .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 363,   -- 357
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 358
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 359
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 360
    .assign "j" (.add (.var "j") (.lit 1)),   -- 361
    .jmp 357,   -- 362
    .jmp 365,   -- 363
    .assign "ns" (.lit 0),   -- 364
    .jmp 366,   -- 365
    .br (.ne (.var "ns") (.sym "NULL" 0)) 383,   -- 366
    .load "os" (Ref.at "stor" (.var "fdt")),   -- 367
    .assign "j" (.lit 0),   -- 368
    .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 378,   -- 369
    .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 370
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 371
    .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 372
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 373
    .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 374
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 375
    .assign "j" (.add (.var "j") (.lit 1)),   -- 376
    .jmp 369,   -- 377
    .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 378
    .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 379
    .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 380
    .assign "gr" (.lit 1),   -- 381
    .jmp 383,   -- 382
    .br (.eq (.var "gr") (.lit 0)) 419,   -- 383
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 384
    .load "w" (Ref.at "waiters" (.var "l")),   -- 385
    .br (.eq (.var "w") (.lit 0)) 389,   -- 386
    .jmp 416,   -- 387
    .jmp 389,   -- 388
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 389
    .prim "preempt_disable",   -- 390
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 391
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 392
    .br (.ne (.var "sv") (.var "tk")) 397,   -- 393
    .prim "pause",   -- 394
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 395
    .jmp 393,   -- 396
    .choose "more" (.lit 2),   -- 397
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 398
    .br (.eq (.var "cnt") (.lit 0)) 401,   -- 399
    .jmp 411,   -- 400
    .choose "t" (.lit 9),   -- 401
    .load "m" (Ref.at "onts" (.var "t")),   -- 402
    .br (.ne (.var "m") (.var "l")) 407,   -- 403
    .choose "t" (.lit 9),   -- 404
    .load "m" (Ref.at "onts" (.var "t")),   -- 405
    .jmp 403,   -- 406
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 407
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 408
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 409
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 410
    .br (.eq (.var "more") (.lit 0)) 414,   -- 411
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 412
    .jmp 414,   -- 413
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 414
    .prim "preempt_enable",   -- 415
    .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 416
    .jmp 456,   -- 417
    .jmp 419,   -- 418
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 419
    .assign "n" (.sym "FD_MAX" 1024),   -- 420
    .jmp 307,   -- 421
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 422
    .load "w" (Ref.at "waiters" (.var "l")),   -- 423
    .br (.eq (.var "w") (.lit 0)) 427,   -- 424
    .jmp 454,   -- 425
    .jmp 427,   -- 426
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 427
    .prim "preempt_disable",   -- 428
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 429
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 430
    .br (.ne (.var "sv") (.var "tk")) 435,   -- 431
    .prim "pause",   -- 432
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 433
    .jmp 431,   -- 434
    .choose "more" (.lit 2),   -- 435
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 436
    .br (.eq (.var "cnt") (.lit 0)) 439,   -- 437
    .jmp 449,   -- 438
    .choose "t" (.lit 9),   -- 439
    .load "m" (Ref.at "onts" (.var "t")),   -- 440
    .br (.ne (.var "m") (.var "l")) 445,   -- 441
    .choose "t" (.lit 9),   -- 442
    .load "m" (Ref.at "onts" (.var "t")),   -- 443
    .jmp 441,   -- 444
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 445
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 446
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 447
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 448
    .br (.eq (.var "more") (.lit 0)) 452,   -- 449
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 450
    .jmp 452,   -- 451
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 452
    .prim "preempt_enable",   -- 453
    .jmp 456,   -- 454
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 455
    .br (.lt (.var "r") (.sym "FD_MAX" 1024)) 458,   -- 456
    .jmp 459,   -- 457
    .assign "pf" (.var "f"),   -- 458
    .jmp 460,   -- 459
    .jmp 461,   -- 460
    .jmp 1740,   -- 461
    .br (.eq (.var "op") (.lit 6)) 551,   -- 462
    .br (.ne (.var "tab") (.lit 0)) 550,   -- 463
    .assign "fdt" (.var "tab"),   -- 464
    .choose "fd" (.lit 1025),   -- 465
    .assign "f" (.sym "NULL" 0),   -- 466
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 548,   -- 467
    .assign "l" (.var "fdt"),   -- 468
    .assign "me" .cpu,   -- 469
    .load "self" (Ref.at "current" (.var "me")),   -- 470
    .br .tt 507,   -- 471
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 472
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 476,   -- 473
    .jmp 507,   -- 474
    .jmp 476,   -- 475
    .load "st" (Ref.at "state" (.var "old")),   -- 476
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 480,   -- 477
    .prim "pause",   -- 478
    .jmp 506,   -- 479
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 480
    .prim "preempt_disable",   -- 481
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 482
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 483
    .br (.ne (.var "sv") (.var "tk")) 488,   -- 484
    .prim "pause",   -- 485
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 486
    .jmp 484,   -- 487
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 488
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 489
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 495,   -- 490
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 491
    .prim "preempt_enable",   -- 492
    .jmp 507,   -- 493
    .jmp 506,   -- 494
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 495
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 496
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 497
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 498
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 499
    .load "st2" (Ref.at "state" (.var "self")),   -- 500
    .br (.eq (.var "st2") (.lit 0)) 505,   -- 501
    .prim "pause",   -- 502
    .load "st2" (Ref.at "state" (.var "self")),   -- 503
    .jmp 501,   -- 504
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 505
    .jmp 471,   -- 506
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 507
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 508
    .br (.lt (.var "fd") (.var "n")) 515,   -- 509
    .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 510
    .br (.ne (.var "f") (.sym "NULL" 0)) 514,   -- 511
    .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 512
    .jmp 514,   -- 513
    .jmp 515,   -- 514
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 515
    .load "w" (Ref.at "waiters" (.var "l")),   -- 516
    .br (.eq (.var "w") (.lit 0)) 520,   -- 517
    .jmp 547,   -- 518
    .jmp 520,   -- 519
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 520
    .prim "preempt_disable",   -- 521
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 522
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 523
    .br (.ne (.var "sv") (.var "tk")) 528,   -- 524
    .prim "pause",   -- 525
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 526
    .jmp 524,   -- 527
    .choose "more" (.lit 2),   -- 528
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 529
    .br (.eq (.var "cnt") (.lit 0)) 532,   -- 530
    .jmp 542,   -- 531
    .choose "t" (.lit 9),   -- 532
    .load "m" (Ref.at "onts" (.var "t")),   -- 533
    .br (.ne (.var "m") (.var "l")) 538,   -- 534
    .choose "t" (.lit 9),   -- 535
    .load "m" (Ref.at "onts" (.var "t")),   -- 536
    .jmp 534,   -- 537
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 538
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 539
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 540
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 541
    .br (.eq (.var "more") (.lit 0)) 545,   -- 542
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 543
    .jmp 545,   -- 544
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 545
    .prim "preempt_enable",   -- 546
    .jmp 548,   -- 547
    .assign "pf" (.var "f"),   -- 548
    .jmp 550,   -- 549
    .jmp 1740,   -- 550
    .br (.eq (.var "op") (.lit 7)) 648,   -- 551
    .br (.ne (.var "tab") (.lit 0)) 647,   -- 552
    .assign "fdt" (.var "tab"),   -- 553
    .choose "fd" (.lit 1025),   -- 554
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 555
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 646,   -- 556
    .assign "l" (.var "fdt"),   -- 557
    .assign "me" .cpu,   -- 558
    .load "self" (Ref.at "current" (.var "me")),   -- 559
    .br .tt 596,   -- 560
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 561
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 565,   -- 562
    .jmp 596,   -- 563
    .jmp 565,   -- 564
    .load "st" (Ref.at "state" (.var "old")),   -- 565
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 569,   -- 566
    .prim "pause",   -- 567
    .jmp 595,   -- 568
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 569
    .prim "preempt_disable",   -- 570
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 571
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 572
    .br (.ne (.var "sv") (.var "tk")) 577,   -- 573
    .prim "pause",   -- 574
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 575
    .jmp 573,   -- 576
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 577
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 578
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 584,   -- 579
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 580
    .prim "preempt_enable",   -- 581
    .jmp 596,   -- 582
    .jmp 595,   -- 583
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 584
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 585
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 586
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 587
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 588
    .load "st2" (Ref.at "state" (.var "self")),   -- 589
    .br (.eq (.var "st2") (.lit 0)) 594,   -- 590
    .prim "pause",   -- 591
    .load "st2" (Ref.at "state" (.var "self")),   -- 592
    .jmp 590,   -- 593
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 594
    .jmp 560,   -- 595
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 596
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 597
    .br (.lt (.var "fd") (.var "n")) 603,   -- 598
    .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 599
    .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 600
    .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 601
    .jmp 604,   -- 602
    .assign "f" (.sym "NULL" 0),   -- 603
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 604
    .load "w" (Ref.at "waiters" (.var "l")),   -- 605
    .br (.eq (.var "w") (.lit 0)) 609,   -- 606
    .jmp 636,   -- 607
    .jmp 609,   -- 608
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 609
    .prim "preempt_disable",   -- 610
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 611
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 612
    .br (.ne (.var "sv") (.var "tk")) 617,   -- 613
    .prim "pause",   -- 614
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 615
    .jmp 613,   -- 616
    .choose "more" (.lit 2),   -- 617
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 618
    .br (.eq (.var "cnt") (.lit 0)) 621,   -- 619
    .jmp 631,   -- 620
    .choose "t" (.lit 9),   -- 621
    .load "m" (Ref.at "onts" (.var "t")),   -- 622
    .br (.ne (.var "m") (.var "l")) 627,   -- 623
    .choose "t" (.lit 9),   -- 624
    .load "m" (Ref.at "onts" (.var "t")),   -- 625
    .jmp 623,   -- 626
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 627
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 628
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 629
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 630
    .br (.eq (.var "more") (.lit 0)) 634,   -- 631
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 632
    .jmp 634,   -- 633
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 634
    .prim "preempt_enable",   -- 635
    .br (.ne (.var "f") (.sym "NULL" 0)) 645,   -- 636
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 637
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 638
    .br (.ne (.var "sn") (.var "ov")) 643,   -- 639
    .assign "ov" (.var "sn"),   -- 640
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 641
    .jmp 639,   -- 642
    .assign "r" (.lit 0),   -- 643
    .jmp 645,   -- 644
    .jmp 646,   -- 645
    .jmp 647,   -- 646
    .jmp 1740,   -- 647
    .br (.eq (.var "op") (.lit 8)) 896,   -- 648
    .br (.ne (.var "tab") (.lit 0)) 895,   -- 649
    .assign "fdt" (.var "tab"),   -- 650
    .choose "oldfd" (.lit 1025),   -- 651
    .choose "newfd" (.lit 1025),   -- 652
    .choose "cloexec" (.lit 2),   -- 653
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 654
    .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 894,   -- 655
    .assign "l" (.var "fdt"),   -- 656
    .assign "me" .cpu,   -- 657
    .load "self" (Ref.at "current" (.var "me")),   -- 658
    .br .tt 695,   -- 659
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 660
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 664,   -- 661
    .jmp 695,   -- 662
    .jmp 664,   -- 663
    .load "st" (Ref.at "state" (.var "old")),   -- 664
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 668,   -- 665
    .prim "pause",   -- 666
    .jmp 694,   -- 667
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 668
    .prim "preempt_disable",   -- 669
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 670
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 671
    .br (.ne (.var "sv") (.var "tk")) 676,   -- 672
    .prim "pause",   -- 673
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 674
    .jmp 672,   -- 675
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 676
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 677
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 683,   -- 678
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 679
    .prim "preempt_enable",   -- 680
    .jmp 695,   -- 681
    .jmp 694,   -- 682
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 683
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 684
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 685
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 686
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 687
    .load "st2" (Ref.at "state" (.var "self")),   -- 688
    .br (.eq (.var "st2") (.lit 0)) 693,   -- 689
    .prim "pause",   -- 690
    .load "st2" (Ref.at "state" (.var "self")),   -- 691
    .jmp 689,   -- 692
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 693
    .jmp 659,   -- 694
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 695
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 696
    .br (.lt (.var "oldfd") (.var "n")) 700,   -- 697
    .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 698
    .jmp 701,   -- 699
    .assign "f" (.sym "NULL" 0),   -- 700
    .br (.eq (.var "f") (.sym "NULL" 0)) 736,   -- 701
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 702
    .load "w" (Ref.at "waiters" (.var "l")),   -- 703
    .br (.eq (.var "w") (.lit 0)) 707,   -- 704
    .jmp 734,   -- 705
    .jmp 707,   -- 706
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 707
    .prim "preempt_disable",   -- 708
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 709
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 710
    .br (.ne (.var "sv") (.var "tk")) 715,   -- 711
    .prim "pause",   -- 712
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 713
    .jmp 711,   -- 714
    .choose "more" (.lit 2),   -- 715
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 716
    .br (.eq (.var "cnt") (.lit 0)) 719,   -- 717
    .jmp 729,   -- 718
    .choose "t" (.lit 9),   -- 719
    .load "m" (Ref.at "onts" (.var "t")),   -- 720
    .br (.ne (.var "m") (.var "l")) 725,   -- 721
    .choose "t" (.lit 9),   -- 722
    .load "m" (Ref.at "onts" (.var "t")),   -- 723
    .jmp 721,   -- 724
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 725
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 726
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 727
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 728
    .br (.eq (.var "more") (.lit 0)) 732,   -- 729
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 730
    .jmp 732,   -- 731
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 732
    .prim "preempt_enable",   -- 733
    .jmp 894,   -- 734
    .jmp 736,   -- 735
    .br (.lt (.var "newfd") (.var "n")) 738,   -- 736
    .jmp 808,   -- 737
    .assign "gr" (.lit 0),   -- 738
    .choose "ns" (.lit 5),   -- 739
    .br (.ne (.var "ns") (.lit 0)) 753,   -- 740
    .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 741
    .br (.eq (.var "sk") (.lit 0)) 751,   -- 742
    .assign "j" (.lit 0),   -- 743
    .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 750,   -- 744
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 745
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 746
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 747
    .assign "j" (.add (.var "j") (.lit 1)),   -- 748
    .jmp 744,   -- 749
    .jmp 752,   -- 750
    .assign "ns" (.lit 0),   -- 751
    .jmp 753,   -- 752
    .br (.ne (.var "ns") (.sym "NULL" 0)) 770,   -- 753
    .load "os" (Ref.at "stor" (.var "fdt")),   -- 754
    .assign "j" (.lit 0),   -- 755
    .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 765,   -- 756
    .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 757
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 758
    .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 759
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 760
    .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 761
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 762
    .assign "j" (.add (.var "j") (.lit 1)),   -- 763
    .jmp 756,   -- 764
    .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 765
    .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 766
    .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 767
    .assign "gr" (.lit 1),   -- 768
    .jmp 770,   -- 769
    .br (.eq (.var "gr") (.lit 0)) 806,   -- 770
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 771
    .load "w" (Ref.at "waiters" (.var "l")),   -- 772
    .br (.eq (.var "w") (.lit 0)) 776,   -- 773
    .jmp 803,   -- 774
    .jmp 776,   -- 775
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 776
    .prim "preempt_disable",   -- 777
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 778
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 779
    .br (.ne (.var "sv") (.var "tk")) 784,   -- 780
    .prim "pause",   -- 781
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 782
    .jmp 780,   -- 783
    .choose "more" (.lit 2),   -- 784
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 785
    .br (.eq (.var "cnt") (.lit 0)) 788,   -- 786
    .jmp 798,   -- 787
    .choose "t" (.lit 9),   -- 788
    .load "m" (Ref.at "onts" (.var "t")),   -- 789
    .br (.ne (.var "m") (.var "l")) 794,   -- 790
    .choose "t" (.lit 9),   -- 791
    .load "m" (Ref.at "onts" (.var "t")),   -- 792
    .jmp 790,   -- 793
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 794
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 795
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 796
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 797
    .br (.eq (.var "more") (.lit 0)) 801,   -- 798
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 799
    .jmp 801,   -- 800
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 801
    .prim "preempt_enable",   -- 802
    .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 803
    .jmp 894,   -- 804
    .jmp 806,   -- 805
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 806
    .assign "n" (.sym "FD_MAX" 1024),   -- 807
    .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 808
    .br (.ne (.var "rv") (.lit 0)) 845,   -- 809
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 810
    .load "w" (Ref.at "waiters" (.var "l")),   -- 811
    .br (.eq (.var "w") (.lit 0)) 815,   -- 812
    .jmp 842,   -- 813
    .jmp 815,   -- 814
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 815
    .prim "preempt_disable",   -- 816
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 817
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 818
    .br (.ne (.var "sv") (.var "tk")) 823,   -- 819
    .prim "pause",   -- 820
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 821
    .jmp 819,   -- 822
    .choose "more" (.lit 2),   -- 823
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 824
    .br (.eq (.var "cnt") (.lit 0)) 827,   -- 825
    .jmp 837,   -- 826
    .choose "t" (.lit 9),   -- 827
    .load "m" (Ref.at "onts" (.var "t")),   -- 828
    .br (.ne (.var "m") (.var "l")) 833,   -- 829
    .choose "t" (.lit 9),   -- 830
    .load "m" (Ref.at "onts" (.var "t")),   -- 831
    .jmp 829,   -- 832
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 833
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 834
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 835
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 836
    .br (.eq (.var "more") (.lit 0)) 840,   -- 837
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 838
    .jmp 840,   -- 839
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 840
    .prim "preempt_enable",   -- 841
    .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 842
    .jmp 894,   -- 843
    .jmp 845,   -- 844
    .load "of" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 845
    .br (.ne (.var "of") (.var "f")) 850,   -- 846
    .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 847
    .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 848
    .jmp 851,   -- 849
    .assign "of" (.sym "NULL" 0),   -- 850
    .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 851
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 852
    .load "w" (Ref.at "waiters" (.var "l")),   -- 853
    .br (.eq (.var "w") (.lit 0)) 857,   -- 854
    .jmp 884,   -- 855
    .jmp 857,   -- 856
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 857
    .prim "preempt_disable",   -- 858
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 859
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 860
    .br (.ne (.var "sv") (.var "tk")) 865,   -- 861
    .prim "pause",   -- 862
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 863
    .jmp 861,   -- 864
    .choose "more" (.lit 2),   -- 865
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 866
    .br (.eq (.var "cnt") (.lit 0)) 869,   -- 867
    .jmp 879,   -- 868
    .choose "t" (.lit 9),   -- 869
    .load "m" (Ref.at "onts" (.var "t")),   -- 870
    .br (.ne (.var "m") (.var "l")) 875,   -- 871
    .choose "t" (.lit 9),   -- 872
    .load "m" (Ref.at "onts" (.var "t")),   -- 873
    .jmp 871,   -- 874
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 875
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 876
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 877
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 878
    .br (.eq (.var "more") (.lit 0)) 882,   -- 879
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 880
    .jmp 882,   -- 881
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 882
    .prim "preempt_enable",   -- 883
    .br (.ne (.var "of") (.sym "NULL" 0)) 892,   -- 884
    .load "ov" (Ref.at "fcnt" (.var "of")),   -- 885
    .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 886
    .br (.ne (.var "sn") (.var "ov")) 891,   -- 887
    .assign "ov" (.var "sn"),   -- 888
    .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 889
    .jmp 887,   -- 890
    .jmp 892,   -- 891
    .assign "r" (.var "newfd"),   -- 892
    .jmp 894,   -- 893
    .jmp 895,   -- 894
    .jmp 1740,   -- 895
    .br (.eq (.var "op") (.lit 9)) 984,   -- 896
    .br (.ne (.var "tab") (.lit 0)) 983,   -- 897
    .assign "fdt" (.var "tab"),   -- 898
    .choose "fd" (.lit 1025),   -- 899
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 900
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 982,   -- 901
    .assign "l" (.var "fdt"),   -- 902
    .assign "me" .cpu,   -- 903
    .load "self" (Ref.at "current" (.var "me")),   -- 904
    .br .tt 941,   -- 905
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 906
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 910,   -- 907
    .jmp 941,   -- 908
    .jmp 910,   -- 909
    .load "st" (Ref.at "state" (.var "old")),   -- 910
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 914,   -- 911
    .prim "pause",   -- 912
    .jmp 940,   -- 913
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 914
    .prim "preempt_disable",   -- 915
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 916
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 917
    .br (.ne (.var "sv") (.var "tk")) 922,   -- 918
    .prim "pause",   -- 919
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 920
    .jmp 918,   -- 921
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 922
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 923
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 929,   -- 924
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 925
    .prim "preempt_enable",   -- 926
    .jmp 941,   -- 927
    .jmp 940,   -- 928
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 929
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 930
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 931
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 932
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 933
    .load "st2" (Ref.at "state" (.var "self")),   -- 934
    .br (.eq (.var "st2") (.lit 0)) 939,   -- 935
    .prim "pause",   -- 936
    .load "st2" (Ref.at "state" (.var "self")),   -- 937
    .jmp 935,   -- 938
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 939
    .jmp 905,   -- 940
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 941
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 942
    .br (.lt (.var "fd") (.var "n")) 949,   -- 943
    .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 944
    .br (.ne (.var "f") (.sym "NULL" 0)) 948,   -- 945
    .load "r" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 946
    .jmp 948,   -- 947
    .jmp 949,   -- 948
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 949
    .load "w" (Ref.at "waiters" (.var "l")),   -- 950
    .br (.eq (.var "w") (.lit 0)) 954,   -- 951
    .jmp 981,   -- 952
    .jmp 954,   -- 953
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 954
    .prim "preempt_disable",   -- 955
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 956
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 957
    .br (.ne (.var "sv") (.var "tk")) 962,   -- 958
    .prim "pause",   -- 959
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 960
    .jmp 958,   -- 961
    .choose "more" (.lit 2),   -- 962
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 963
    .br (.eq (.var "cnt") (.lit 0)) 966,   -- 964
    .jmp 976,   -- 965
    .choose "t" (.lit 9),   -- 966
    .load "m" (Ref.at "onts" (.var "t")),   -- 967
    .br (.ne (.var "m") (.var "l")) 972,   -- 968
    .choose "t" (.lit 9),   -- 969
    .load "m" (Ref.at "onts" (.var "t")),   -- 970
    .jmp 968,   -- 971
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 972
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 973
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 974
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 975
    .br (.eq (.var "more") (.lit 0)) 979,   -- 976
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 977
    .jmp 979,   -- 978
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 979
    .prim "preempt_enable",   -- 980
    .jmp 982,   -- 981
    .jmp 983,   -- 982
    .jmp 1740,   -- 983
    .br (.eq (.var "op") (.lit 10)) 1074,   -- 984
    .br (.ne (.var "tab") (.lit 0)) 1073,   -- 985
    .assign "fdt" (.var "tab"),   -- 986
    .choose "fd" (.lit 1025),   -- 987
    .choose "on" (.lit 2),   -- 988
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 989
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1072,   -- 990
    .assign "l" (.var "fdt"),   -- 991
    .assign "me" .cpu,   -- 992
    .load "self" (Ref.at "current" (.var "me")),   -- 993
    .br .tt 1030,   -- 994
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 995
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 999,   -- 996
    .jmp 1030,   -- 997
    .jmp 999,   -- 998
    .load "st" (Ref.at "state" (.var "old")),   -- 999
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1003,   -- 1000
    .prim "pause",   -- 1001
    .jmp 1029,   -- 1002
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1003
    .prim "preempt_disable",   -- 1004
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1005
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1006
    .br (.ne (.var "sv") (.var "tk")) 1011,   -- 1007
    .prim "pause",   -- 1008
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1009
    .jmp 1007,   -- 1010
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1011
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1012
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1018,   -- 1013
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1014
    .prim "preempt_enable",   -- 1015
    .jmp 1030,   -- 1016
    .jmp 1029,   -- 1017
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1018
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1019
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1020
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1021
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1022
    .load "st2" (Ref.at "state" (.var "self")),   -- 1023
    .br (.eq (.var "st2") (.lit 0)) 1028,   -- 1024
    .prim "pause",   -- 1025
    .load "st2" (Ref.at "state" (.var "self")),   -- 1026
    .jmp 1024,   -- 1027
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1028
    .jmp 994,   -- 1029
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1030
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 1031
    .br (.lt (.var "fd") (.var "n")) 1039,   -- 1032
    .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1033
    .br (.ne (.var "f") (.sym "NULL" 0)) 1038,   -- 1034
    .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 1035
    .assign "r" (.lit 0),   -- 1036
    .jmp 1038,   -- 1037
    .jmp 1039,   -- 1038
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1039
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1040
    .br (.eq (.var "w") (.lit 0)) 1044,   -- 1041
    .jmp 1071,   -- 1042
    .jmp 1044,   -- 1043
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1044
    .prim "preempt_disable",   -- 1045
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1046
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1047
    .br (.ne (.var "sv") (.var "tk")) 1052,   -- 1048
    .prim "pause",   -- 1049
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1050
    .jmp 1048,   -- 1051
    .choose "more" (.lit 2),   -- 1052
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1053
    .br (.eq (.var "cnt") (.lit 0)) 1056,   -- 1054
    .jmp 1066,   -- 1055
    .choose "t" (.lit 9),   -- 1056
    .load "m" (Ref.at "onts" (.var "t")),   -- 1057
    .br (.ne (.var "m") (.var "l")) 1062,   -- 1058
    .choose "t" (.lit 9),   -- 1059
    .load "m" (Ref.at "onts" (.var "t")),   -- 1060
    .jmp 1058,   -- 1061
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1062
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1063
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1064
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1065
    .br (.eq (.var "more") (.lit 0)) 1069,   -- 1066
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1067
    .jmp 1069,   -- 1068
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1069
    .prim "preempt_enable",   -- 1070
    .jmp 1072,   -- 1071
    .jmp 1073,   -- 1072
    .jmp 1740,   -- 1073
    .br (.eq (.var "op") (.lit 11)) 1639,   -- 1074
    .br (.ne (.var "tab") (.lit 0)) 1638,   -- 1075
    .assign "fdt" (.var "tab"),   -- 1076
    .assign "rb" (.sym "FD_MAX" 1024),   -- 1077
    .choose "minfd" (.lit 1025),   -- 1078
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1079
    .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1270,   -- 1080
    .assign "l" (.var "fdt"),   -- 1081
    .assign "me" .cpu,   -- 1082
    .load "self" (Ref.at "current" (.var "me")),   -- 1083
    .br .tt 1120,   -- 1084
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1085
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1089,   -- 1086
    .jmp 1120,   -- 1087
    .jmp 1089,   -- 1088
    .load "st" (Ref.at "state" (.var "old")),   -- 1089
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1093,   -- 1090
    .prim "pause",   -- 1091
    .jmp 1119,   -- 1092
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1093
    .prim "preempt_disable",   -- 1094
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1095
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1096
    .br (.ne (.var "sv") (.var "tk")) 1101,   -- 1097
    .prim "pause",   -- 1098
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1099
    .jmp 1097,   -- 1100
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1101
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1102
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1108,   -- 1103
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1104
    .prim "preempt_enable",   -- 1105
    .jmp 1120,   -- 1106
    .jmp 1119,   -- 1107
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1108
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1109
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1110
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1111
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1112
    .load "st2" (Ref.at "state" (.var "self")),   -- 1113
    .br (.eq (.var "st2") (.lit 0)) 1118,   -- 1114
    .prim "pause",   -- 1115
    .load "st2" (Ref.at "state" (.var "self")),   -- 1116
    .jmp 1114,   -- 1117
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1118
    .jmp 1084,   -- 1119
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1120
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 1121
    .assign "i" (.var "minfd"),   -- 1122
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1237,   -- 1123
    .br (.lt (.var "i") (.var "n")) 1166,   -- 1124
    .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1125
    .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1126
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1164,   -- 1127
    .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 1128
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1129
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1130
    .br (.eq (.var "w") (.lit 0)) 1134,   -- 1131
    .jmp 1161,   -- 1132
    .jmp 1134,   -- 1133
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1134
    .prim "preempt_disable",   -- 1135
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1136
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1137
    .br (.ne (.var "sv") (.var "tk")) 1142,   -- 1138
    .prim "pause",   -- 1139
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1140
    .jmp 1138,   -- 1141
    .choose "more" (.lit 2),   -- 1142
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1143
    .br (.eq (.var "cnt") (.lit 0)) 1146,   -- 1144
    .jmp 1156,   -- 1145
    .choose "t" (.lit 9),   -- 1146
    .load "m" (Ref.at "onts" (.var "t")),   -- 1147
    .br (.ne (.var "m") (.var "l")) 1152,   -- 1148
    .choose "t" (.lit 9),   -- 1149
    .load "m" (Ref.at "onts" (.var "t")),   -- 1150
    .jmp 1148,   -- 1151
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1152
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1153
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1154
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1155
    .br (.eq (.var "more") (.lit 0)) 1159,   -- 1156
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1157
    .jmp 1159,   -- 1158
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1159
    .prim "preempt_enable",   -- 1160
    .assign "r" (.var "i"),   -- 1161
    .jmp 1271,   -- 1162
    .jmp 1164,   -- 1163
    .assign "i" (.add (.var "i") (.lit 1)),   -- 1164
    .jmp 1236,   -- 1165
    .assign "gr" (.lit 0),   -- 1166
    .choose "ns" (.lit 5),   -- 1167
    .br (.ne (.var "ns") (.lit 0)) 1181,   -- 1168
    .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1169
    .br (.eq (.var "sk") (.lit 0)) 1179,   -- 1170
    .assign "j" (.lit 0),   -- 1171
    .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1178,   -- 1172
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1173
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1174
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1175
    .assign "j" (.add (.var "j") (.lit 1)),   -- 1176
    .jmp 1172,   -- 1177
    .jmp 1180,   -- 1178
    .assign "ns" (.lit 0),   -- 1179
    .jmp 1181,   -- 1180
    .br (.ne (.var "ns") (.sym "NULL" 0)) 1198,   -- 1181
    .load "os" (Ref.at "stor" (.var "fdt")),   -- 1182
    .assign "j" (.lit 0),   -- 1183
    .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1193,   -- 1184
    .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1185
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1186
    .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1187
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1188
    .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1189
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1190
    .assign "j" (.add (.var "j") (.lit 1)),   -- 1191
    .jmp 1184,   -- 1192
    .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1193
    .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1194
    .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1195
    .assign "gr" (.lit 1),   -- 1196
    .jmp 1198,   -- 1197
    .br (.eq (.var "gr") (.lit 0)) 1234,   -- 1198
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1199
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1200
    .br (.eq (.var "w") (.lit 0)) 1204,   -- 1201
    .jmp 1231,   -- 1202
    .jmp 1204,   -- 1203
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1204
    .prim "preempt_disable",   -- 1205
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1206
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1207
    .br (.ne (.var "sv") (.var "tk")) 1212,   -- 1208
    .prim "pause",   -- 1209
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1210
    .jmp 1208,   -- 1211
    .choose "more" (.lit 2),   -- 1212
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1213
    .br (.eq (.var "cnt") (.lit 0)) 1216,   -- 1214
    .jmp 1226,   -- 1215
    .choose "t" (.lit 9),   -- 1216
    .load "m" (Ref.at "onts" (.var "t")),   -- 1217
    .br (.ne (.var "m") (.var "l")) 1222,   -- 1218
    .choose "t" (.lit 9),   -- 1219
    .load "m" (Ref.at "onts" (.var "t")),   -- 1220
    .jmp 1218,   -- 1221
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1222
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1223
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1224
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1225
    .br (.eq (.var "more") (.lit 0)) 1229,   -- 1226
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1227
    .jmp 1229,   -- 1228
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1229
    .prim "preempt_enable",   -- 1230
    .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1231
    .jmp 1271,   -- 1232
    .jmp 1234,   -- 1233
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1234
    .assign "n" (.sym "FD_MAX" 1024),   -- 1235
    .jmp 1123,   -- 1236
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1237
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1238
    .br (.eq (.var "w") (.lit 0)) 1242,   -- 1239
    .jmp 1269,   -- 1240
    .jmp 1242,   -- 1241
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1242
    .prim "preempt_disable",   -- 1243
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1244
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1245
    .br (.ne (.var "sv") (.var "tk")) 1250,   -- 1246
    .prim "pause",   -- 1247
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1248
    .jmp 1246,   -- 1249
    .choose "more" (.lit 2),   -- 1250
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1251
    .br (.eq (.var "cnt") (.lit 0)) 1254,   -- 1252
    .jmp 1264,   -- 1253
    .choose "t" (.lit 9),   -- 1254
    .load "m" (Ref.at "onts" (.var "t")),   -- 1255
    .br (.ne (.var "m") (.var "l")) 1260,   -- 1256
    .choose "t" (.lit 9),   -- 1257
    .load "m" (Ref.at "onts" (.var "t")),   -- 1258
    .jmp 1256,   -- 1259
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1260
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1261
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1262
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1263
    .br (.eq (.var "more") (.lit 0)) 1267,   -- 1264
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1265
    .jmp 1267,   -- 1266
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1267
    .prim "preempt_enable",   -- 1268
    .jmp 1271,   -- 1269
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1270
    .assign "ra" (.var "r"),   -- 1271
    .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 1637,   -- 1272
    .choose "two" (.lit 2),   -- 1273
    .br (.ne (.var "two") (.lit 0)) 1470,   -- 1274
    .choose "minfd" (.lit 1025),   -- 1275
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1276
    .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1467,   -- 1277
    .assign "l" (.var "fdt"),   -- 1278
    .assign "me" .cpu,   -- 1279
    .load "self" (Ref.at "current" (.var "me")),   -- 1280
    .br .tt 1317,   -- 1281
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1282
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1286,   -- 1283
    .jmp 1317,   -- 1284
    .jmp 1286,   -- 1285
    .load "st" (Ref.at "state" (.var "old")),   -- 1286
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1290,   -- 1287
    .prim "pause",   -- 1288
    .jmp 1316,   -- 1289
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1290
    .prim "preempt_disable",   -- 1291
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1292
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1293
    .br (.ne (.var "sv") (.var "tk")) 1298,   -- 1294
    .prim "pause",   -- 1295
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1296
    .jmp 1294,   -- 1297
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1298
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1299
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1305,   -- 1300
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1301
    .prim "preempt_enable",   -- 1302
    .jmp 1317,   -- 1303
    .jmp 1316,   -- 1304
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1305
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1306
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1307
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1308
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1309
    .load "st2" (Ref.at "state" (.var "self")),   -- 1310
    .br (.eq (.var "st2") (.lit 0)) 1315,   -- 1311
    .prim "pause",   -- 1312
    .load "st2" (Ref.at "state" (.var "self")),   -- 1313
    .jmp 1311,   -- 1314
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1315
    .jmp 1281,   -- 1316
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1317
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 1318
    .assign "i" (.var "minfd"),   -- 1319
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1434,   -- 1320
    .br (.lt (.var "i") (.var "n")) 1363,   -- 1321
    .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1322
    .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1323
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1361,   -- 1324
    .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 1325
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1326
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1327
    .br (.eq (.var "w") (.lit 0)) 1331,   -- 1328
    .jmp 1358,   -- 1329
    .jmp 1331,   -- 1330
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1331
    .prim "preempt_disable",   -- 1332
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1333
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1334
    .br (.ne (.var "sv") (.var "tk")) 1339,   -- 1335
    .prim "pause",   -- 1336
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1337
    .jmp 1335,   -- 1338
    .choose "more" (.lit 2),   -- 1339
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1340
    .br (.eq (.var "cnt") (.lit 0)) 1343,   -- 1341
    .jmp 1353,   -- 1342
    .choose "t" (.lit 9),   -- 1343
    .load "m" (Ref.at "onts" (.var "t")),   -- 1344
    .br (.ne (.var "m") (.var "l")) 1349,   -- 1345
    .choose "t" (.lit 9),   -- 1346
    .load "m" (Ref.at "onts" (.var "t")),   -- 1347
    .jmp 1345,   -- 1348
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1349
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1350
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1351
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1352
    .br (.eq (.var "more") (.lit 0)) 1356,   -- 1353
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1354
    .jmp 1356,   -- 1355
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1356
    .prim "preempt_enable",   -- 1357
    .assign "r" (.var "i"),   -- 1358
    .jmp 1468,   -- 1359
    .jmp 1361,   -- 1360
    .assign "i" (.add (.var "i") (.lit 1)),   -- 1361
    .jmp 1433,   -- 1362
    .assign "gr" (.lit 0),   -- 1363
    .choose "ns" (.lit 5),   -- 1364
    .br (.ne (.var "ns") (.lit 0)) 1378,   -- 1365
    .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1366
    .br (.eq (.var "sk") (.lit 0)) 1376,   -- 1367
    .assign "j" (.lit 0),   -- 1368
    .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1375,   -- 1369
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1370
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1371
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1372
    .assign "j" (.add (.var "j") (.lit 1)),   -- 1373
    .jmp 1369,   -- 1374
    .jmp 1377,   -- 1375
    .assign "ns" (.lit 0),   -- 1376
    .jmp 1378,   -- 1377
    .br (.ne (.var "ns") (.sym "NULL" 0)) 1395,   -- 1378
    .load "os" (Ref.at "stor" (.var "fdt")),   -- 1379
    .assign "j" (.lit 0),   -- 1380
    .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1390,   -- 1381
    .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1382
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1383
    .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1384
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1385
    .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1386
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1387
    .assign "j" (.add (.var "j") (.lit 1)),   -- 1388
    .jmp 1381,   -- 1389
    .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1390
    .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1391
    .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1392
    .assign "gr" (.lit 1),   -- 1393
    .jmp 1395,   -- 1394
    .br (.eq (.var "gr") (.lit 0)) 1431,   -- 1395
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1396
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1397
    .br (.eq (.var "w") (.lit 0)) 1401,   -- 1398
    .jmp 1428,   -- 1399
    .jmp 1401,   -- 1400
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1401
    .prim "preempt_disable",   -- 1402
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1403
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1404
    .br (.ne (.var "sv") (.var "tk")) 1409,   -- 1405
    .prim "pause",   -- 1406
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1407
    .jmp 1405,   -- 1408
    .choose "more" (.lit 2),   -- 1409
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1410
    .br (.eq (.var "cnt") (.lit 0)) 1413,   -- 1411
    .jmp 1423,   -- 1412
    .choose "t" (.lit 9),   -- 1413
    .load "m" (Ref.at "onts" (.var "t")),   -- 1414
    .br (.ne (.var "m") (.var "l")) 1419,   -- 1415
    .choose "t" (.lit 9),   -- 1416
    .load "m" (Ref.at "onts" (.var "t")),   -- 1417
    .jmp 1415,   -- 1418
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1419
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1420
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1421
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1422
    .br (.eq (.var "more") (.lit 0)) 1426,   -- 1423
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1424
    .jmp 1426,   -- 1425
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1426
    .prim "preempt_enable",   -- 1427
    .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1428
    .jmp 1468,   -- 1429
    .jmp 1431,   -- 1430
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1431
    .assign "n" (.sym "FD_MAX" 1024),   -- 1432
    .jmp 1320,   -- 1433
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1434
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1435
    .br (.eq (.var "w") (.lit 0)) 1439,   -- 1436
    .jmp 1466,   -- 1437
    .jmp 1439,   -- 1438
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1439
    .prim "preempt_disable",   -- 1440
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1441
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1442
    .br (.ne (.var "sv") (.var "tk")) 1447,   -- 1443
    .prim "pause",   -- 1444
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1445
    .jmp 1443,   -- 1446
    .choose "more" (.lit 2),   -- 1447
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1448
    .br (.eq (.var "cnt") (.lit 0)) 1451,   -- 1449
    .jmp 1461,   -- 1450
    .choose "t" (.lit 9),   -- 1451
    .load "m" (Ref.at "onts" (.var "t")),   -- 1452
    .br (.ne (.var "m") (.var "l")) 1457,   -- 1453
    .choose "t" (.lit 9),   -- 1454
    .load "m" (Ref.at "onts" (.var "t")),   -- 1455
    .jmp 1453,   -- 1456
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1457
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1458
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1459
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1460
    .br (.eq (.var "more") (.lit 0)) 1464,   -- 1461
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1462
    .jmp 1464,   -- 1463
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1464
    .prim "preempt_enable",   -- 1465
    .jmp 1468,   -- 1466
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1467
    .assign "rb" (.var "r"),   -- 1468
    .jmp 1470,   -- 1469
    .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 1636,   -- 1470
    .assign "fd" (.var "ra"),   -- 1471
    .assign "f" (.sym "NULL" 0),   -- 1472
    .choose "go" (.lit 2),   -- 1473
    .br (.ne (.var "go") (.lit 0)) 1482,   -- 1474
    .choose "nf" (.lit 3),   -- 1475
    .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1476
    .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1477
    .br (.eq (.var "ok") (.lit 0)) 1481,   -- 1478
    .assign "f" (.var "nf"),   -- 1479
    .jmp 1481,   -- 1480
    .jmp 1482,   -- 1481
    .br (.ne (.var "f") (.sym "NULL" 0)) 1560,   -- 1482
    .choose "cloexec" (.lit 2),   -- 1483
    .assign "l" (.var "fdt"),   -- 1484
    .assign "me" .cpu,   -- 1485
    .load "self" (Ref.at "current" (.var "me")),   -- 1486
    .br .tt 1523,   -- 1487
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1488
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1492,   -- 1489
    .jmp 1523,   -- 1490
    .jmp 1492,   -- 1491
    .load "st" (Ref.at "state" (.var "old")),   -- 1492
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1496,   -- 1493
    .prim "pause",   -- 1494
    .jmp 1522,   -- 1495
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1496
    .prim "preempt_disable",   -- 1497
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1498
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1499
    .br (.ne (.var "sv") (.var "tk")) 1504,   -- 1500
    .prim "pause",   -- 1501
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1502
    .jmp 1500,   -- 1503
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1504
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1505
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1511,   -- 1506
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1507
    .prim "preempt_enable",   -- 1508
    .jmp 1523,   -- 1509
    .jmp 1522,   -- 1510
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1511
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1512
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1513
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1514
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1515
    .load "st2" (Ref.at "state" (.var "self")),   -- 1516
    .br (.eq (.var "st2") (.lit 0)) 1521,   -- 1517
    .prim "pause",   -- 1518
    .load "st2" (Ref.at "state" (.var "self")),   -- 1519
    .jmp 1517,   -- 1520
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1521
    .jmp 1487,   -- 1522
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1523
    .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1524
    .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 1525
    .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 1526
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1527
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1528
    .br (.eq (.var "w") (.lit 0)) 1532,   -- 1529
    .jmp 1559,   -- 1530
    .jmp 1532,   -- 1531
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1532
    .prim "preempt_disable",   -- 1533
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1534
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1535
    .br (.ne (.var "sv") (.var "tk")) 1540,   -- 1536
    .prim "pause",   -- 1537
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1538
    .jmp 1536,   -- 1539
    .choose "more" (.lit 2),   -- 1540
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1541
    .br (.eq (.var "cnt") (.lit 0)) 1544,   -- 1542
    .jmp 1554,   -- 1543
    .choose "t" (.lit 9),   -- 1544
    .load "m" (Ref.at "onts" (.var "t")),   -- 1545
    .br (.ne (.var "m") (.var "l")) 1550,   -- 1546
    .choose "t" (.lit 9),   -- 1547
    .load "m" (Ref.at "onts" (.var "t")),   -- 1548
    .jmp 1546,   -- 1549
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1550
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1551
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1552
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1553
    .br (.eq (.var "more") (.lit 0)) 1557,   -- 1554
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1555
    .jmp 1557,   -- 1556
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1557
    .prim "preempt_enable",   -- 1558
    .jmp 1633,   -- 1559
    .assign "l" (.var "fdt"),   -- 1560
    .assign "me" .cpu,   -- 1561
    .load "self" (Ref.at "current" (.var "me")),   -- 1562
    .br .tt 1599,   -- 1563
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1564
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1568,   -- 1565
    .jmp 1599,   -- 1566
    .jmp 1568,   -- 1567
    .load "st" (Ref.at "state" (.var "old")),   -- 1568
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1572,   -- 1569
    .prim "pause",   -- 1570
    .jmp 1598,   -- 1571
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1572
    .prim "preempt_disable",   -- 1573
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1574
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1575
    .br (.ne (.var "sv") (.var "tk")) 1580,   -- 1576
    .prim "pause",   -- 1577
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1578
    .jmp 1576,   -- 1579
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1580
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1581
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1587,   -- 1582
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1583
    .prim "preempt_enable",   -- 1584
    .jmp 1599,   -- 1585
    .jmp 1598,   -- 1586
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1587
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1588
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1589
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1590
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1591
    .load "st2" (Ref.at "state" (.var "self")),   -- 1592
    .br (.eq (.var "st2") (.lit 0)) 1597,   -- 1593
    .prim "pause",   -- 1594
    .load "st2" (Ref.at "state" (.var "self")),   -- 1595
    .jmp 1593,   -- 1596
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1597
    .jmp 1563,   -- 1598
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1599
    .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1600
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1601
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1602
    .br (.eq (.var "w") (.lit 0)) 1606,   -- 1603
    .jmp 1633,   -- 1604
    .jmp 1606,   -- 1605
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1606
    .prim "preempt_disable",   -- 1607
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1608
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1609
    .br (.ne (.var "sv") (.var "tk")) 1614,   -- 1610
    .prim "pause",   -- 1611
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1612
    .jmp 1610,   -- 1613
    .choose "more" (.lit 2),   -- 1614
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1615
    .br (.eq (.var "cnt") (.lit 0)) 1618,   -- 1616
    .jmp 1628,   -- 1617
    .choose "t" (.lit 9),   -- 1618
    .load "m" (Ref.at "onts" (.var "t")),   -- 1619
    .br (.ne (.var "m") (.var "l")) 1624,   -- 1620
    .choose "t" (.lit 9),   -- 1621
    .load "m" (Ref.at "onts" (.var "t")),   -- 1622
    .jmp 1620,   -- 1623
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1624
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1625
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1626
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1627
    .br (.eq (.var "more") (.lit 0)) 1631,   -- 1628
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1629
    .jmp 1631,   -- 1630
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1631
    .prim "preempt_enable",   -- 1632
    .assign "ra" (.var "rb"),   -- 1633
    .assign "rb" (.sym "FD_MAX" 1024),   -- 1634
    .jmp 1470,   -- 1635
    .jmp 1637,   -- 1636
    .jmp 1638,   -- 1637
    .jmp 1740,   -- 1638
    .br (.ne (.var "tab") (.lit 0)) 1740,   -- 1639
    .assign "fdt" (.var "tab"),   -- 1640
    .assign "i" (.lit 0),   -- 1641
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1739,   -- 1642
    .assign "l" (.var "fdt"),   -- 1643
    .assign "me" .cpu,   -- 1644
    .load "self" (Ref.at "current" (.var "me")),   -- 1645
    .br .tt 1682,   -- 1646
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1647
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1651,   -- 1648
    .jmp 1682,   -- 1649
    .jmp 1651,   -- 1650
    .load "st" (Ref.at "state" (.var "old")),   -- 1651
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1655,   -- 1652
    .prim "pause",   -- 1653
    .jmp 1681,   -- 1654
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1655
    .prim "preempt_disable",   -- 1656
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1657
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1658
    .br (.ne (.var "sv") (.var "tk")) 1663,   -- 1659
    .prim "pause",   -- 1660
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1661
    .jmp 1659,   -- 1662
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1663
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1664
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1670,   -- 1665
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1666
    .prim "preempt_enable",   -- 1667
    .jmp 1682,   -- 1668
    .jmp 1681,   -- 1669
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1670
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1671
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1672
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1673
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1674
    .load "st2" (Ref.at "state" (.var "self")),   -- 1675
    .br (.eq (.var "st2") (.lit 0)) 1680,   -- 1676
    .prim "pause",   -- 1677
    .load "st2" (Ref.at "state" (.var "self")),   -- 1678
    .jmp 1676,   -- 1679
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1680
    .jmp 1646,   -- 1681
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1682
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 1683
    .assign "f" (.sym "NULL" 0),   -- 1684
    .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "f") (.sym "NULL" 0))) 1695,   -- 1685
    .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1686
    .load "e" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1687
    .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 1693,   -- 1688
    .assign "f" (.var "s"),   -- 1689
    .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 1690
    .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 1691
    .jmp 1693,   -- 1692
    .assign "i" (.add (.var "i") (.lit 1)),   -- 1693
    .jmp 1685,   -- 1694
    .br (.lt (.var "i") (.var "n")) 1697,   -- 1695
    .jmp 1698,   -- 1696
    .assign "i" (.sym "FD_MAX" 1024),   -- 1697
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1698
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1699
    .br (.eq (.var "w") (.lit 0)) 1703,   -- 1700
    .jmp 1730,   -- 1701
    .jmp 1703,   -- 1702
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1703
    .prim "preempt_disable",   -- 1704
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1705
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1706
    .br (.ne (.var "sv") (.var "tk")) 1711,   -- 1707
    .prim "pause",   -- 1708
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1709
    .jmp 1707,   -- 1710
    .choose "more" (.lit 2),   -- 1711
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1712
    .br (.eq (.var "cnt") (.lit 0)) 1715,   -- 1713
    .jmp 1725,   -- 1714
    .choose "t" (.lit 9),   -- 1715
    .load "m" (Ref.at "onts" (.var "t")),   -- 1716
    .br (.ne (.var "m") (.var "l")) 1721,   -- 1717
    .choose "t" (.lit 9),   -- 1718
    .load "m" (Ref.at "onts" (.var "t")),   -- 1719
    .jmp 1717,   -- 1720
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1721
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1722
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1723
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1724
    .br (.eq (.var "more") (.lit 0)) 1728,   -- 1725
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1726
    .jmp 1728,   -- 1727
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1728
    .prim "preempt_enable",   -- 1729
    .br (.ne (.var "f") (.sym "NULL" 0)) 1738,   -- 1730
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1731
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1732
    .br (.ne (.var "sn") (.var "ov")) 1737,   -- 1733
    .assign "ov" (.var "sn"),   -- 1734
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1735
    .jmp 1733,   -- 1736
    .jmp 1738,   -- 1737
    .jmp 1642,   -- 1738
    .jmp 1740,   -- 1739
    .br (.ne (.var "pt") (.lit 0)) 1773,   -- 1740
    .assign "fdt" (.var "pt"),   -- 1741
    .load "ov" (Ref.at "refs" (.var "fdt")),   -- 1742
    .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1743
    .br (.ne (.var "sn") (.var "ov")) 1748,   -- 1744
    .assign "ov" (.var "sn"),   -- 1745
    .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1746
    .jmp 1744,   -- 1747
    .br (.ne (.var "ov") (.lit 1)) 1751,   -- 1748
    .jmp 1771,   -- 1749
    .jmp 1751,   -- 1750
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1751
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 1752
    .assign "i" (.lit 0),   -- 1753
    .br (.lt (.var "i") (.var "n")) 1768,   -- 1754
    .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1755
    .br (.ne (.var "f") (.sym "NULL" 0)) 1765,   -- 1756
    .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 1757
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1758
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1759
    .br (.ne (.var "sn") (.var "ov")) 1764,   -- 1760
    .assign "ov" (.var "sn"),   -- 1761
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1762
    .jmp 1760,   -- 1763
    .jmp 1765,   -- 1764
    .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 1765
    .assign "i" (.add (.var "i") (.lit 1)),   -- 1766
    .jmp 1754,   -- 1767
    .store (Ref.at "stor" (.var "fdt")) (.lit 0),   -- 1768
    .xchg "_" (Ref.at "slive" (.var "sl")) (.lit 0),   -- 1769
    .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 1770
    .assign "pt" (.lit 0),   -- 1771
    .jmp 1773,   -- 1772
    .br (.ne (.var "pf") (.lit 0)) 1783,   -- 1773
    .assign "f" (.var "pf"),   -- 1774
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1775
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1776
    .br (.ne (.var "sn") (.var "ov")) 1781,   -- 1777
    .assign "ov" (.var "sn"),   -- 1778
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1779
    .jmp 1777,   -- 1780
    .assign "pf" (.lit 0),   -- 1781
    .jmp 1783,   -- 1782
    .choose "op" (.lit 16),   -- 1783
    .br (.eq (.var "op") (.lit 13)) 2270,   -- 1784
    .choose "fd" (.lit 1025),   -- 1785
    .choose "cloexec" (.lit 2),   -- 1786
    .choose "minfd" (.lit 1025),   -- 1787
    .choose "on" (.lit 2),   -- 1788
    .choose "cmd" (.lit 1031),   -- 1789
    .assign "fdt" (.var "tab"),   -- 1790
    .br (.eq (.var "fdt") (.sym "NULL" 0)) 1793,   -- 1791
    .jmp 2269,   -- 1792
    .assign "f" (.sym "NULL" 0),   -- 1793
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1875,   -- 1794
    .assign "l" (.var "fdt"),   -- 1795
    .assign "me" .cpu,   -- 1796
    .load "self" (Ref.at "current" (.var "me")),   -- 1797
    .br .tt 1834,   -- 1798
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1799
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1803,   -- 1800
    .jmp 1834,   -- 1801
    .jmp 1803,   -- 1802
    .load "st" (Ref.at "state" (.var "old")),   -- 1803
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1807,   -- 1804
    .prim "pause",   -- 1805
    .jmp 1833,   -- 1806
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1807
    .prim "preempt_disable",   -- 1808
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1809
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1810
    .br (.ne (.var "sv") (.var "tk")) 1815,   -- 1811
    .prim "pause",   -- 1812
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1813
    .jmp 1811,   -- 1814
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1815
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1816
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1822,   -- 1817
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1818
    .prim "preempt_enable",   -- 1819
    .jmp 1834,   -- 1820
    .jmp 1833,   -- 1821
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1822
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1823
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1824
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1825
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1826
    .load "st2" (Ref.at "state" (.var "self")),   -- 1827
    .br (.eq (.var "st2") (.lit 0)) 1832,   -- 1828
    .prim "pause",   -- 1829
    .load "st2" (Ref.at "state" (.var "self")),   -- 1830
    .jmp 1828,   -- 1831
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1832
    .jmp 1798,   -- 1833
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1834
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 1835
    .br (.lt (.var "fd") (.var "n")) 1842,   -- 1836
    .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1837
    .br (.ne (.var "f") (.sym "NULL" 0)) 1841,   -- 1838
    .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1839
    .jmp 1841,   -- 1840
    .jmp 1842,   -- 1841
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1842
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1843
    .br (.eq (.var "w") (.lit 0)) 1847,   -- 1844
    .jmp 1874,   -- 1845
    .jmp 1847,   -- 1846
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1847
    .prim "preempt_disable",   -- 1848
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1849
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1850
    .br (.ne (.var "sv") (.var "tk")) 1855,   -- 1851
    .prim "pause",   -- 1852
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1853
    .jmp 1851,   -- 1854
    .choose "more" (.lit 2),   -- 1855
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1856
    .br (.eq (.var "cnt") (.lit 0)) 1859,   -- 1857
    .jmp 1869,   -- 1858
    .choose "t" (.lit 9),   -- 1859
    .load "m" (Ref.at "onts" (.var "t")),   -- 1860
    .br (.ne (.var "m") (.var "l")) 1865,   -- 1861
    .choose "t" (.lit 9),   -- 1862
    .load "m" (Ref.at "onts" (.var "t")),   -- 1863
    .jmp 1861,   -- 1864
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1865
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1866
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1867
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1868
    .br (.eq (.var "more") (.lit 0)) 1872,   -- 1869
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1870
    .jmp 1872,   -- 1871
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1872
    .prim "preempt_enable",   -- 1873
    .jmp 1875,   -- 1874
    .assign "hf" (.var "f"),   -- 1875
    .br (.eq (.var "hf") (.sym "NULL" 0)) 1878,   -- 1876
    .jmp 2269,   -- 1877
    .choose "rf" (.lit 2),   -- 1878
    .br (.and (.ne (.var "rf") (.lit 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD" 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030)) (.and (.ne (.var "cmd") (.sym "F_GETFD" 1)) (.and (.ne (.var "cmd") (.sym "F_SETFD" 2)) (.ne (.var "cmd") (.sym "F_GETFL" 3))))))) 1887,   -- 1879
    .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1880
    .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1881
    .br (.ne (.var "sn") (.var "ov")) 1886,   -- 1882
    .assign "ov" (.var "sn"),   -- 1883
    .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1884
    .jmp 1882,   -- 1885
    .jmp 2269,   -- 1886
    .br (.or (.eq (.var "cmd") (.sym "F_DUPFD" 0)) (.eq (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030))) 2090,   -- 1887
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1888
    .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 2080,   -- 1889
    .assign "l" (.var "fdt"),   -- 1890
    .assign "me" .cpu,   -- 1891
    .load "self" (Ref.at "current" (.var "me")),   -- 1892
    .br .tt 1929,   -- 1893
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1894
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1898,   -- 1895
    .jmp 1929,   -- 1896
    .jmp 1898,   -- 1897
    .load "st" (Ref.at "state" (.var "old")),   -- 1898
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1902,   -- 1899
    .prim "pause",   -- 1900
    .jmp 1928,   -- 1901
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1902
    .prim "preempt_disable",   -- 1903
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1904
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1905
    .br (.ne (.var "sv") (.var "tk")) 1910,   -- 1906
    .prim "pause",   -- 1907
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1908
    .jmp 1906,   -- 1909
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1910
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1911
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1917,   -- 1912
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1913
    .prim "preempt_enable",   -- 1914
    .jmp 1929,   -- 1915
    .jmp 1928,   -- 1916
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1917
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1918
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1919
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1920
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1921
    .load "st2" (Ref.at "state" (.var "self")),   -- 1922
    .br (.eq (.var "st2") (.lit 0)) 1927,   -- 1923
    .prim "pause",   -- 1924
    .load "st2" (Ref.at "state" (.var "self")),   -- 1925
    .jmp 1923,   -- 1926
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1927
    .jmp 1893,   -- 1928
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1929
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 1930
    .assign "i" (.var "minfd"),   -- 1931
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 2047,   -- 1932
    .br (.lt (.var "i") (.var "n")) 1976,   -- 1933
    .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1934
    .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1935
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1974,   -- 1936
    .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 1937
    .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 1938
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1939
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1940
    .br (.eq (.var "w") (.lit 0)) 1944,   -- 1941
    .jmp 1971,   -- 1942
    .jmp 1944,   -- 1943
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1944
    .prim "preempt_disable",   -- 1945
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1946
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1947
    .br (.ne (.var "sv") (.var "tk")) 1952,   -- 1948
    .prim "pause",   -- 1949
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1950
    .jmp 1948,   -- 1951
    .choose "more" (.lit 2),   -- 1952
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1953
    .br (.eq (.var "cnt") (.lit 0)) 1956,   -- 1954
    .jmp 1966,   -- 1955
    .choose "t" (.lit 9),   -- 1956
    .load "m" (Ref.at "onts" (.var "t")),   -- 1957
    .br (.ne (.var "m") (.var "l")) 1962,   -- 1958
    .choose "t" (.lit 9),   -- 1959
    .load "m" (Ref.at "onts" (.var "t")),   -- 1960
    .jmp 1958,   -- 1961
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1962
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1963
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1964
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1965
    .br (.eq (.var "more") (.lit 0)) 1969,   -- 1966
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1967
    .jmp 1969,   -- 1968
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1969
    .prim "preempt_enable",   -- 1970
    .assign "r" (.var "i"),   -- 1971
    .jmp 2081,   -- 1972
    .jmp 1974,   -- 1973
    .assign "i" (.add (.var "i") (.lit 1)),   -- 1974
    .jmp 2046,   -- 1975
    .assign "gr" (.lit 0),   -- 1976
    .choose "ns" (.lit 5),   -- 1977
    .br (.ne (.var "ns") (.lit 0)) 1991,   -- 1978
    .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1979
    .br (.eq (.var "sk") (.lit 0)) 1989,   -- 1980
    .assign "j" (.lit 0),   -- 1981
    .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1988,   -- 1982
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1983
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1984
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1985
    .assign "j" (.add (.var "j") (.lit 1)),   -- 1986
    .jmp 1982,   -- 1987
    .jmp 1990,   -- 1988
    .assign "ns" (.lit 0),   -- 1989
    .jmp 1991,   -- 1990
    .br (.ne (.var "ns") (.sym "NULL" 0)) 2008,   -- 1991
    .load "os" (Ref.at "stor" (.var "fdt")),   -- 1992
    .assign "j" (.lit 0),   -- 1993
    .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 2003,   -- 1994
    .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1995
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1996
    .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1997
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1998
    .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1999
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 2000
    .assign "j" (.add (.var "j") (.lit 1)),   -- 2001
    .jmp 1994,   -- 2002
    .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 2003
    .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 2004
    .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 2005
    .assign "gr" (.lit 1),   -- 2006
    .jmp 2008,   -- 2007
    .br (.eq (.var "gr") (.lit 0)) 2044,   -- 2008
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2009
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2010
    .br (.eq (.var "w") (.lit 0)) 2014,   -- 2011
    .jmp 2041,   -- 2012
    .jmp 2014,   -- 2013
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2014
    .prim "preempt_disable",   -- 2015
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2016
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2017
    .br (.ne (.var "sv") (.var "tk")) 2022,   -- 2018
    .prim "pause",   -- 2019
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2020
    .jmp 2018,   -- 2021
    .choose "more" (.lit 2),   -- 2022
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2023
    .br (.eq (.var "cnt") (.lit 0)) 2026,   -- 2024
    .jmp 2036,   -- 2025
    .choose "t" (.lit 9),   -- 2026
    .load "m" (Ref.at "onts" (.var "t")),   -- 2027
    .br (.ne (.var "m") (.var "l")) 2032,   -- 2028
    .choose "t" (.lit 9),   -- 2029
    .load "m" (Ref.at "onts" (.var "t")),   -- 2030
    .jmp 2028,   -- 2031
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2032
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2033
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2034
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2035
    .br (.eq (.var "more") (.lit 0)) 2039,   -- 2036
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2037
    .jmp 2039,   -- 2038
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2039
    .prim "preempt_enable",   -- 2040
    .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 2041
    .jmp 2081,   -- 2042
    .jmp 2044,   -- 2043
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2044
    .assign "n" (.sym "FD_MAX" 1024),   -- 2045
    .jmp 1932,   -- 2046
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2047
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2048
    .br (.eq (.var "w") (.lit 0)) 2052,   -- 2049
    .jmp 2079,   -- 2050
    .jmp 2052,   -- 2051
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2052
    .prim "preempt_disable",   -- 2053
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2054
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2055
    .br (.ne (.var "sv") (.var "tk")) 2060,   -- 2056
    .prim "pause",   -- 2057
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2058
    .jmp 2056,   -- 2059
    .choose "more" (.lit 2),   -- 2060
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2061
    .br (.eq (.var "cnt") (.lit 0)) 2064,   -- 2062
    .jmp 2074,   -- 2063
    .choose "t" (.lit 9),   -- 2064
    .load "m" (Ref.at "onts" (.var "t")),   -- 2065
    .br (.ne (.var "m") (.var "l")) 2070,   -- 2066
    .choose "t" (.lit 9),   -- 2067
    .load "m" (Ref.at "onts" (.var "t")),   -- 2068
    .jmp 2066,   -- 2069
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2070
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2071
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2072
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2073
    .br (.eq (.var "more") (.lit 0)) 2077,   -- 2074
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2075
    .jmp 2077,   -- 2076
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2077
    .prim "preempt_enable",   -- 2078
    .jmp 2081,   -- 2079
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2080
    .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "r")) 2089,   -- 2081
    .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 2082
    .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2083
    .br (.ne (.var "sn") (.var "ov")) 2088,   -- 2084
    .assign "ov" (.var "sn"),   -- 2085
    .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2086
    .jmp 2084,   -- 2087
    .jmp 2089,   -- 2088
    .jmp 2269,   -- 2089
    .br (.eq (.var "cmd") (.sym "F_GETFD" 1)) 2174,   -- 2090
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2091
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 2173,   -- 2092
    .assign "l" (.var "fdt"),   -- 2093
    .assign "me" .cpu,   -- 2094
    .load "self" (Ref.at "current" (.var "me")),   -- 2095
    .br .tt 2132,   -- 2096
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2097
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2101,   -- 2098
    .jmp 2132,   -- 2099
    .jmp 2101,   -- 2100
    .load "st" (Ref.at "state" (.var "old")),   -- 2101
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2105,   -- 2102
    .prim "pause",   -- 2103
    .jmp 2131,   -- 2104
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2105
    .prim "preempt_disable",   -- 2106
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2107
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2108
    .br (.ne (.var "sv") (.var "tk")) 2113,   -- 2109
    .prim "pause",   -- 2110
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2111
    .jmp 2109,   -- 2112
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2113
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2114
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2120,   -- 2115
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2116
    .prim "preempt_enable",   -- 2117
    .jmp 2132,   -- 2118
    .jmp 2131,   -- 2119
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2120
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2121
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2122
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2123
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2124
    .load "st2" (Ref.at "state" (.var "self")),   -- 2125
    .br (.eq (.var "st2") (.lit 0)) 2130,   -- 2126
    .prim "pause",   -- 2127
    .load "st2" (Ref.at "state" (.var "self")),   -- 2128
    .jmp 2126,   -- 2129
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2130
    .jmp 2096,   -- 2131
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2132
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 2133
    .br (.lt (.var "fd") (.var "n")) 2140,   -- 2134
    .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 2135
    .br (.ne (.var "f") (.sym "NULL" 0)) 2139,   -- 2136
    .load "r" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 2137
    .jmp 2139,   -- 2138
    .jmp 2140,   -- 2139
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2140
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2141
    .br (.eq (.var "w") (.lit 0)) 2145,   -- 2142
    .jmp 2172,   -- 2143
    .jmp 2145,   -- 2144
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2145
    .prim "preempt_disable",   -- 2146
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2147
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2148
    .br (.ne (.var "sv") (.var "tk")) 2153,   -- 2149
    .prim "pause",   -- 2150
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2151
    .jmp 2149,   -- 2152
    .choose "more" (.lit 2),   -- 2153
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2154
    .br (.eq (.var "cnt") (.lit 0)) 2157,   -- 2155
    .jmp 2167,   -- 2156
    .choose "t" (.lit 9),   -- 2157
    .load "m" (Ref.at "onts" (.var "t")),   -- 2158
    .br (.ne (.var "m") (.var "l")) 2163,   -- 2159
    .choose "t" (.lit 9),   -- 2160
    .load "m" (Ref.at "onts" (.var "t")),   -- 2161
    .jmp 2159,   -- 2162
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2163
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2164
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2165
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2166
    .br (.eq (.var "more") (.lit 0)) 2170,   -- 2167
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2168
    .jmp 2170,   -- 2169
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2170
    .prim "preempt_enable",   -- 2171
    .jmp 2173,   -- 2172
    .jmp 2263,   -- 2173
    .br (.eq (.var "cmd") (.sym "F_SETFD" 2)) 2259,   -- 2174
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2175
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 2258,   -- 2176
    .assign "l" (.var "fdt"),   -- 2177
    .assign "me" .cpu,   -- 2178
    .load "self" (Ref.at "current" (.var "me")),   -- 2179
    .br .tt 2216,   -- 2180
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2181
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2185,   -- 2182
    .jmp 2216,   -- 2183
    .jmp 2185,   -- 2184
    .load "st" (Ref.at "state" (.var "old")),   -- 2185
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2189,   -- 2186
    .prim "pause",   -- 2187
    .jmp 2215,   -- 2188
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2189
    .prim "preempt_disable",   -- 2190
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2191
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2192
    .br (.ne (.var "sv") (.var "tk")) 2197,   -- 2193
    .prim "pause",   -- 2194
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2195
    .jmp 2193,   -- 2196
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2197
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2198
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2204,   -- 2199
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2200
    .prim "preempt_enable",   -- 2201
    .jmp 2216,   -- 2202
    .jmp 2215,   -- 2203
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2204
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2205
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2206
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2207
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2208
    .load "st2" (Ref.at "state" (.var "self")),   -- 2209
    .br (.eq (.var "st2") (.lit 0)) 2214,   -- 2210
    .prim "pause",   -- 2211
    .load "st2" (Ref.at "state" (.var "self")),   -- 2212
    .jmp 2210,   -- 2213
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2214
    .jmp 2180,   -- 2215
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2216
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 2217
    .br (.lt (.var "fd") (.var "n")) 2225,   -- 2218
    .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 2219
    .br (.ne (.var "f") (.sym "NULL" 0)) 2224,   -- 2220
    .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 2221
    .assign "r" (.lit 0),   -- 2222
    .jmp 2224,   -- 2223
    .jmp 2225,   -- 2224
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2225
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2226
    .br (.eq (.var "w") (.lit 0)) 2230,   -- 2227
    .jmp 2257,   -- 2228
    .jmp 2230,   -- 2229
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2230
    .prim "preempt_disable",   -- 2231
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2232
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2233
    .br (.ne (.var "sv") (.var "tk")) 2238,   -- 2234
    .prim "pause",   -- 2235
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2236
    .jmp 2234,   -- 2237
    .choose "more" (.lit 2),   -- 2238
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2239
    .br (.eq (.var "cnt") (.lit 0)) 2242,   -- 2240
    .jmp 2252,   -- 2241
    .choose "t" (.lit 9),   -- 2242
    .load "m" (Ref.at "onts" (.var "t")),   -- 2243
    .br (.ne (.var "m") (.var "l")) 2248,   -- 2244
    .choose "t" (.lit 9),   -- 2245
    .load "m" (Ref.at "onts" (.var "t")),   -- 2246
    .jmp 2244,   -- 2247
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2248
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2249
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2250
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2251
    .br (.eq (.var "more") (.lit 0)) 2255,   -- 2252
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2253
    .jmp 2255,   -- 2254
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2255
    .prim "preempt_enable",   -- 2256
    .jmp 2258,   -- 2257
    .jmp 2263,   -- 2258
    .br (.eq (.var "cmd") (.sym "F_GETFL" 3)) 2261,   -- 2259
    .jmp 2263,   -- 2260
    .br (.eq (.var "cmd") (.sym "F_SETFL" 4)) 2263,   -- 2261
    .jmp 2263,   -- 2262
    .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 2263
    .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2264
    .br (.ne (.var "sn") (.var "ov")) 2269,   -- 2265
    .assign "ov" (.var "sn"),   -- 2266
    .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2267
    .jmp 2265,   -- 2268
    .jmp 3210,   -- 2269
    .br (.eq (.var "op") (.lit 14)) 3133,   -- 2270
    .assign "fdt" (.var "tab"),   -- 2271
    .br (.eq (.var "fdt") (.sym "NULL" 0)) 2275,   -- 2272
    .assign "pr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 2273
    .jmp 2800,   -- 2274
    .choose "fl" (.lit 2),   -- 2275
    .br (.eq (.var "fl") (.lit 0)) 2279,   -- 2276
    .assign "pr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2277
    .jmp 2800,   -- 2278
    .choose "nf" (.lit 3),   -- 2279
    .assign "nf" (.add (.var "nf") (.lit 1)),   -- 2280
    .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 2281
    .br (.eq (.var "ok") (.lit 0)) 2299,   -- 2282
    .assign "fa" (.var "nf"),   -- 2283
    .choose "nf" (.lit 3),   -- 2284
    .assign "nf" (.add (.var "nf") (.lit 1)),   -- 2285
    .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 2286
    .br (.eq (.var "ok") (.lit 0)) 2291,   -- 2287
    .assign "fb" (.var "nf"),   -- 2288
    .assign "pr" (.lit 0),   -- 2289
    .jmp 2298,   -- 2290
    .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 2291
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2292
    .br (.ne (.var "sn") (.var "ov")) 2297,   -- 2293
    .assign "ov" (.var "sn"),   -- 2294
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2295
    .jmp 2293,   -- 2296
    .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 2297
    .jmp 2300,   -- 2298
    .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 2299
    .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 2800,   -- 2300
    .assign "minfd" (.lit 0),   -- 2301
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 2302
    .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 2493,   -- 2303
    .assign "l" (.var "fdt"),   -- 2304
    .assign "me" .cpu,   -- 2305
    .load "self" (Ref.at "current" (.var "me")),   -- 2306
    .br .tt 2343,   -- 2307
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2308
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2312,   -- 2309
    .jmp 2343,   -- 2310
    .jmp 2312,   -- 2311
    .load "st" (Ref.at "state" (.var "old")),   -- 2312
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2316,   -- 2313
    .prim "pause",   -- 2314
    .jmp 2342,   -- 2315
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2316
    .prim "preempt_disable",   -- 2317
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2318
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2319
    .br (.ne (.var "sv") (.var "tk")) 2324,   -- 2320
    .prim "pause",   -- 2321
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2322
    .jmp 2320,   -- 2323
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2324
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2325
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2331,   -- 2326
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2327
    .prim "preempt_enable",   -- 2328
    .jmp 2343,   -- 2329
    .jmp 2342,   -- 2330
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2331
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2332
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2333
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2334
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2335
    .load "st2" (Ref.at "state" (.var "self")),   -- 2336
    .br (.eq (.var "st2") (.lit 0)) 2341,   -- 2337
    .prim "pause",   -- 2338
    .load "st2" (Ref.at "state" (.var "self")),   -- 2339
    .jmp 2337,   -- 2340
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2341
    .jmp 2307,   -- 2342
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2343
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 2344
    .assign "i" (.var "minfd"),   -- 2345
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 2460,   -- 2346
    .br (.lt (.var "i") (.var "n")) 2389,   -- 2347
    .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2348
    .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2349
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 2387,   -- 2350
    .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 2351
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2352
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2353
    .br (.eq (.var "w") (.lit 0)) 2357,   -- 2354
    .jmp 2384,   -- 2355
    .jmp 2357,   -- 2356
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2357
    .prim "preempt_disable",   -- 2358
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2359
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2360
    .br (.ne (.var "sv") (.var "tk")) 2365,   -- 2361
    .prim "pause",   -- 2362
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2363
    .jmp 2361,   -- 2364
    .choose "more" (.lit 2),   -- 2365
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2366
    .br (.eq (.var "cnt") (.lit 0)) 2369,   -- 2367
    .jmp 2379,   -- 2368
    .choose "t" (.lit 9),   -- 2369
    .load "m" (Ref.at "onts" (.var "t")),   -- 2370
    .br (.ne (.var "m") (.var "l")) 2375,   -- 2371
    .choose "t" (.lit 9),   -- 2372
    .load "m" (Ref.at "onts" (.var "t")),   -- 2373
    .jmp 2371,   -- 2374
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2375
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2376
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2377
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2378
    .br (.eq (.var "more") (.lit 0)) 2382,   -- 2379
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2380
    .jmp 2382,   -- 2381
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2382
    .prim "preempt_enable",   -- 2383
    .assign "r" (.var "i"),   -- 2384
    .jmp 2494,   -- 2385
    .jmp 2387,   -- 2386
    .assign "i" (.add (.var "i") (.lit 1)),   -- 2387
    .jmp 2459,   -- 2388
    .assign "gr" (.lit 0),   -- 2389
    .choose "ns" (.lit 5),   -- 2390
    .br (.ne (.var "ns") (.lit 0)) 2404,   -- 2391
    .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 2392
    .br (.eq (.var "sk") (.lit 0)) 2402,   -- 2393
    .assign "j" (.lit 0),   -- 2394
    .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 2401,   -- 2395
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2396
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2397
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2398
    .assign "j" (.add (.var "j") (.lit 1)),   -- 2399
    .jmp 2395,   -- 2400
    .jmp 2403,   -- 2401
    .assign "ns" (.lit 0),   -- 2402
    .jmp 2404,   -- 2403
    .br (.ne (.var "ns") (.sym "NULL" 0)) 2421,   -- 2404
    .load "os" (Ref.at "stor" (.var "fdt")),   -- 2405
    .assign "j" (.lit 0),   -- 2406
    .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 2416,   -- 2407
    .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2408
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 2409
    .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2410
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 2411
    .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2412
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 2413
    .assign "j" (.add (.var "j") (.lit 1)),   -- 2414
    .jmp 2407,   -- 2415
    .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 2416
    .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 2417
    .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 2418
    .assign "gr" (.lit 1),   -- 2419
    .jmp 2421,   -- 2420
    .br (.eq (.var "gr") (.lit 0)) 2457,   -- 2421
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2422
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2423
    .br (.eq (.var "w") (.lit 0)) 2427,   -- 2424
    .jmp 2454,   -- 2425
    .jmp 2427,   -- 2426
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2427
    .prim "preempt_disable",   -- 2428
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2429
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2430
    .br (.ne (.var "sv") (.var "tk")) 2435,   -- 2431
    .prim "pause",   -- 2432
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2433
    .jmp 2431,   -- 2434
    .choose "more" (.lit 2),   -- 2435
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2436
    .br (.eq (.var "cnt") (.lit 0)) 2439,   -- 2437
    .jmp 2449,   -- 2438
    .choose "t" (.lit 9),   -- 2439
    .load "m" (Ref.at "onts" (.var "t")),   -- 2440
    .br (.ne (.var "m") (.var "l")) 2445,   -- 2441
    .choose "t" (.lit 9),   -- 2442
    .load "m" (Ref.at "onts" (.var "t")),   -- 2443
    .jmp 2441,   -- 2444
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2445
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2446
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2447
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2448
    .br (.eq (.var "more") (.lit 0)) 2452,   -- 2449
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2450
    .jmp 2452,   -- 2451
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2452
    .prim "preempt_enable",   -- 2453
    .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 2454
    .jmp 2494,   -- 2455
    .jmp 2457,   -- 2456
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2457
    .assign "n" (.sym "FD_MAX" 1024),   -- 2458
    .jmp 2346,   -- 2459
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2460
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2461
    .br (.eq (.var "w") (.lit 0)) 2465,   -- 2462
    .jmp 2492,   -- 2463
    .jmp 2465,   -- 2464
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2465
    .prim "preempt_disable",   -- 2466
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2467
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2468
    .br (.ne (.var "sv") (.var "tk")) 2473,   -- 2469
    .prim "pause",   -- 2470
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2471
    .jmp 2469,   -- 2472
    .choose "more" (.lit 2),   -- 2473
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2474
    .br (.eq (.var "cnt") (.lit 0)) 2477,   -- 2475
    .jmp 2487,   -- 2476
    .choose "t" (.lit 9),   -- 2477
    .load "m" (Ref.at "onts" (.var "t")),   -- 2478
    .br (.ne (.var "m") (.var "l")) 2483,   -- 2479
    .choose "t" (.lit 9),   -- 2480
    .load "m" (Ref.at "onts" (.var "t")),   -- 2481
    .jmp 2479,   -- 2482
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2483
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2484
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2485
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2486
    .br (.eq (.var "more") (.lit 0)) 2490,   -- 2487
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2488
    .jmp 2490,   -- 2489
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2490
    .prim "preempt_enable",   -- 2491
    .jmp 2494,   -- 2492
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2493
    .assign "ra" (.var "r"),   -- 2494
    .br (.lt (.var "ra") (.sym "ERR_FIRST" 18446744073709547521)) 2786,   -- 2495
    .assign "minfd" (.lit 0),   -- 2496
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 2497
    .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 2688,   -- 2498
    .assign "l" (.var "fdt"),   -- 2499
    .assign "me" .cpu,   -- 2500
    .load "self" (Ref.at "current" (.var "me")),   -- 2501
    .br .tt 2538,   -- 2502
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2503
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2507,   -- 2504
    .jmp 2538,   -- 2505
    .jmp 2507,   -- 2506
    .load "st" (Ref.at "state" (.var "old")),   -- 2507
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2511,   -- 2508
    .prim "pause",   -- 2509
    .jmp 2537,   -- 2510
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2511
    .prim "preempt_disable",   -- 2512
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2513
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2514
    .br (.ne (.var "sv") (.var "tk")) 2519,   -- 2515
    .prim "pause",   -- 2516
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2517
    .jmp 2515,   -- 2518
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2519
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2520
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2526,   -- 2521
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2522
    .prim "preempt_enable",   -- 2523
    .jmp 2538,   -- 2524
    .jmp 2537,   -- 2525
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2526
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2527
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2528
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2529
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2530
    .load "st2" (Ref.at "state" (.var "self")),   -- 2531
    .br (.eq (.var "st2") (.lit 0)) 2536,   -- 2532
    .prim "pause",   -- 2533
    .load "st2" (Ref.at "state" (.var "self")),   -- 2534
    .jmp 2532,   -- 2535
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2536
    .jmp 2502,   -- 2537
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2538
    .load "n" (Ref.at "cap" (.var "fdt")),   -- 2539
    .assign "i" (.var "minfd"),   -- 2540
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 2655,   -- 2541
    .br (.lt (.var "i") (.var "n")) 2584,   -- 2542
    .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2543
    .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2544
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 2582,   -- 2545
    .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 2546
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2547
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2548
    .br (.eq (.var "w") (.lit 0)) 2552,   -- 2549
    .jmp 2579,   -- 2550
    .jmp 2552,   -- 2551
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2552
    .prim "preempt_disable",   -- 2553
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2554
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2555
    .br (.ne (.var "sv") (.var "tk")) 2560,   -- 2556
    .prim "pause",   -- 2557
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2558
    .jmp 2556,   -- 2559
    .choose "more" (.lit 2),   -- 2560
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2561
    .br (.eq (.var "cnt") (.lit 0)) 2564,   -- 2562
    .jmp 2574,   -- 2563
    .choose "t" (.lit 9),   -- 2564
    .load "m" (Ref.at "onts" (.var "t")),   -- 2565
    .br (.ne (.var "m") (.var "l")) 2570,   -- 2566
    .choose "t" (.lit 9),   -- 2567
    .load "m" (Ref.at "onts" (.var "t")),   -- 2568
    .jmp 2566,   -- 2569
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2570
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2571
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2572
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2573
    .br (.eq (.var "more") (.lit 0)) 2577,   -- 2574
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2575
    .jmp 2577,   -- 2576
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2577
    .prim "preempt_enable",   -- 2578
    .assign "r" (.var "i"),   -- 2579
    .jmp 2689,   -- 2580
    .jmp 2582,   -- 2581
    .assign "i" (.add (.var "i") (.lit 1)),   -- 2582
    .jmp 2654,   -- 2583
    .assign "gr" (.lit 0),   -- 2584
    .choose "ns" (.lit 5),   -- 2585
    .br (.ne (.var "ns") (.lit 0)) 2599,   -- 2586
    .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 2587
    .br (.eq (.var "sk") (.lit 0)) 2597,   -- 2588
    .assign "j" (.lit 0),   -- 2589
    .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 2596,   -- 2590
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2591
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2592
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2593
    .assign "j" (.add (.var "j") (.lit 1)),   -- 2594
    .jmp 2590,   -- 2595
    .jmp 2598,   -- 2596
    .assign "ns" (.lit 0),   -- 2597
    .jmp 2599,   -- 2598
    .br (.ne (.var "ns") (.sym "NULL" 0)) 2616,   -- 2599
    .load "os" (Ref.at "stor" (.var "fdt")),   -- 2600
    .assign "j" (.lit 0),   -- 2601
    .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 2611,   -- 2602
    .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2603
    .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 2604
    .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2605
    .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 2606
    .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2607
    .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 2608
    .assign "j" (.add (.var "j") (.lit 1)),   -- 2609
    .jmp 2602,   -- 2610
    .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 2611
    .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 2612
    .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 2613
    .assign "gr" (.lit 1),   -- 2614
    .jmp 2616,   -- 2615
    .br (.eq (.var "gr") (.lit 0)) 2652,   -- 2616
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2617
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2618
    .br (.eq (.var "w") (.lit 0)) 2622,   -- 2619
    .jmp 2649,   -- 2620
    .jmp 2622,   -- 2621
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2622
    .prim "preempt_disable",   -- 2623
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2624
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2625
    .br (.ne (.var "sv") (.var "tk")) 2630,   -- 2626
    .prim "pause",   -- 2627
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2628
    .jmp 2626,   -- 2629
    .choose "more" (.lit 2),   -- 2630
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2631
    .br (.eq (.var "cnt") (.lit 0)) 2634,   -- 2632
    .jmp 2644,   -- 2633
    .choose "t" (.lit 9),   -- 2634
    .load "m" (Ref.at "onts" (.var "t")),   -- 2635
    .br (.ne (.var "m") (.var "l")) 2640,   -- 2636
    .choose "t" (.lit 9),   -- 2637
    .load "m" (Ref.at "onts" (.var "t")),   -- 2638
    .jmp 2636,   -- 2639
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2640
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2641
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2642
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2643
    .br (.eq (.var "more") (.lit 0)) 2647,   -- 2644
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2645
    .jmp 2647,   -- 2646
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2647
    .prim "preempt_enable",   -- 2648
    .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 2649
    .jmp 2689,   -- 2650
    .jmp 2652,   -- 2651
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2652
    .assign "n" (.sym "FD_MAX" 1024),   -- 2653
    .jmp 2541,   -- 2654
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2655
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2656
    .br (.eq (.var "w") (.lit 0)) 2660,   -- 2657
    .jmp 2687,   -- 2658
    .jmp 2660,   -- 2659
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2660
    .prim "preempt_disable",   -- 2661
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2662
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2663
    .br (.ne (.var "sv") (.var "tk")) 2668,   -- 2664
    .prim "pause",   -- 2665
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2666
    .jmp 2664,   -- 2667
    .choose "more" (.lit 2),   -- 2668
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2669
    .br (.eq (.var "cnt") (.lit 0)) 2672,   -- 2670
    .jmp 2682,   -- 2671
    .choose "t" (.lit 9),   -- 2672
    .load "m" (Ref.at "onts" (.var "t")),   -- 2673
    .br (.ne (.var "m") (.var "l")) 2678,   -- 2674
    .choose "t" (.lit 9),   -- 2675
    .load "m" (Ref.at "onts" (.var "t")),   -- 2676
    .jmp 2674,   -- 2677
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2678
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2679
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2680
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2681
    .br (.eq (.var "more") (.lit 0)) 2685,   -- 2682
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2683
    .jmp 2685,   -- 2684
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2685
    .prim "preempt_enable",   -- 2686
    .jmp 2689,   -- 2687
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2688
    .assign "rb" (.var "r"),   -- 2689
    .br (.lt (.var "rb") (.sym "ERR_FIRST" 18446744073709547521)) 2698,   -- 2690
    .assign "kT" (.var "fdt"),   -- 2691
    .assign "kA" (.var "ra"),   -- 2692
    .assign "kB" (.var "rb"),   -- 2693
    .assign "kRd" (.var "fa"),   -- 2694
    .assign "kWr" (.var "fb"),   -- 2695
    .assign "pr" (.lit 0),   -- 2696
    .jmp 2785,   -- 2697
    .assign "fd" (.var "ra"),   -- 2698
    .assign "l" (.var "fdt"),   -- 2699
    .assign "me" .cpu,   -- 2700
    .load "self" (Ref.at "current" (.var "me")),   -- 2701
    .br .tt 2738,   -- 2702
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2703
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2707,   -- 2704
    .jmp 2738,   -- 2705
    .jmp 2707,   -- 2706
    .load "st" (Ref.at "state" (.var "old")),   -- 2707
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2711,   -- 2708
    .prim "pause",   -- 2709
    .jmp 2737,   -- 2710
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2711
    .prim "preempt_disable",   -- 2712
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2713
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2714
    .br (.ne (.var "sv") (.var "tk")) 2719,   -- 2715
    .prim "pause",   -- 2716
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2717
    .jmp 2715,   -- 2718
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2719
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2720
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2726,   -- 2721
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2722
    .prim "preempt_enable",   -- 2723
    .jmp 2738,   -- 2724
    .jmp 2737,   -- 2725
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2726
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2727
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2728
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2729
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2730
    .load "st2" (Ref.at "state" (.var "self")),   -- 2731
    .br (.eq (.var "st2") (.lit 0)) 2736,   -- 2732
    .prim "pause",   -- 2733
    .load "st2" (Ref.at "state" (.var "self")),   -- 2734
    .jmp 2732,   -- 2735
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2736
    .jmp 2702,   -- 2737
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2738
    .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2739
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2740
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2741
    .br (.eq (.var "w") (.lit 0)) 2745,   -- 2742
    .jmp 2772,   -- 2743
    .jmp 2745,   -- 2744
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2745
    .prim "preempt_disable",   -- 2746
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2747
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2748
    .br (.ne (.var "sv") (.var "tk")) 2753,   -- 2749
    .prim "pause",   -- 2750
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2751
    .jmp 2749,   -- 2752
    .choose "more" (.lit 2),   -- 2753
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2754
    .br (.eq (.var "cnt") (.lit 0)) 2757,   -- 2755
    .jmp 2767,   -- 2756
    .choose "t" (.lit 9),   -- 2757
    .load "m" (Ref.at "onts" (.var "t")),   -- 2758
    .br (.ne (.var "m") (.var "l")) 2763,   -- 2759
    .choose "t" (.lit 9),   -- 2760
    .load "m" (Ref.at "onts" (.var "t")),   -- 2761
    .jmp 2759,   -- 2762
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2763
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2764
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2765
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2766
    .br (.eq (.var "more") (.lit 0)) 2770,   -- 2767
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2768
    .jmp 2770,   -- 2769
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2770
    .prim "preempt_enable",   -- 2771
    .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 2772
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2773
    .br (.ne (.var "sn") (.var "ov")) 2778,   -- 2774
    .assign "ov" (.var "sn"),   -- 2775
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2776
    .jmp 2774,   -- 2777
    .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 2778
    .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2779
    .br (.ne (.var "sn") (.var "ov")) 2784,   -- 2780
    .assign "ov" (.var "sn"),   -- 2781
    .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2782
    .jmp 2780,   -- 2783
    .assign "pr" (.var "rb"),   -- 2784
    .jmp 2799,   -- 2785
    .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 2786
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2787
    .br (.ne (.var "sn") (.var "ov")) 2792,   -- 2788
    .assign "ov" (.var "sn"),   -- 2789
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2790
    .jmp 2788,   -- 2791
    .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 2792
    .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2793
    .br (.ne (.var "sn") (.var "ov")) 2798,   -- 2794
    .assign "ov" (.var "sn"),   -- 2795
    .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2796
    .jmp 2794,   -- 2797
    .assign "pr" (.var "ra"),   -- 2798
    .jmp 2800,   -- 2799
    .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 3132,   -- 2800
    .choose "go" (.lit 2),   -- 2801
    .br (.ne (.var "go") (.lit 0)) 2970,   -- 2802
    .assign "fdt" (.var "kT"),   -- 2803
    .assign "ra" (.var "kA"),   -- 2804
    .assign "rb" (.var "kB"),   -- 2805
    .assign "fa" (.var "kRd"),   -- 2806
    .assign "fb" (.var "kWr"),   -- 2807
    .assign "fd" (.var "ra"),   -- 2808
    .assign "l" (.var "fdt"),   -- 2809
    .assign "me" .cpu,   -- 2810
    .load "self" (Ref.at "current" (.var "me")),   -- 2811
    .br .tt 2848,   -- 2812
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2813
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2817,   -- 2814
    .jmp 2848,   -- 2815
    .jmp 2817,   -- 2816
    .load "st" (Ref.at "state" (.var "old")),   -- 2817
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2821,   -- 2818
    .prim "pause",   -- 2819
    .jmp 2847,   -- 2820
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2821
    .prim "preempt_disable",   -- 2822
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2823
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2824
    .br (.ne (.var "sv") (.var "tk")) 2829,   -- 2825
    .prim "pause",   -- 2826
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2827
    .jmp 2825,   -- 2828
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2829
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2830
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2836,   -- 2831
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2832
    .prim "preempt_enable",   -- 2833
    .jmp 2848,   -- 2834
    .jmp 2847,   -- 2835
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2836
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2837
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2838
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2839
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2840
    .load "st2" (Ref.at "state" (.var "self")),   -- 2841
    .br (.eq (.var "st2") (.lit 0)) 2846,   -- 2842
    .prim "pause",   -- 2843
    .load "st2" (Ref.at "state" (.var "self")),   -- 2844
    .jmp 2842,   -- 2845
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2846
    .jmp 2812,   -- 2847
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2848
    .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2849
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2850
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2851
    .br (.eq (.var "w") (.lit 0)) 2855,   -- 2852
    .jmp 2882,   -- 2853
    .jmp 2855,   -- 2854
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2855
    .prim "preempt_disable",   -- 2856
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2857
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2858
    .br (.ne (.var "sv") (.var "tk")) 2863,   -- 2859
    .prim "pause",   -- 2860
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2861
    .jmp 2859,   -- 2862
    .choose "more" (.lit 2),   -- 2863
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2864
    .br (.eq (.var "cnt") (.lit 0)) 2867,   -- 2865
    .jmp 2877,   -- 2866
    .choose "t" (.lit 9),   -- 2867
    .load "m" (Ref.at "onts" (.var "t")),   -- 2868
    .br (.ne (.var "m") (.var "l")) 2873,   -- 2869
    .choose "t" (.lit 9),   -- 2870
    .load "m" (Ref.at "onts" (.var "t")),   -- 2871
    .jmp 2869,   -- 2872
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2873
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2874
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2875
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2876
    .br (.eq (.var "more") (.lit 0)) 2880,   -- 2877
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2878
    .jmp 2880,   -- 2879
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2880
    .prim "preempt_enable",   -- 2881
    .assign "fd" (.var "rb"),   -- 2882
    .assign "l" (.var "fdt"),   -- 2883
    .assign "me" .cpu,   -- 2884
    .load "self" (Ref.at "current" (.var "me")),   -- 2885
    .br .tt 2922,   -- 2886
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2887
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2891,   -- 2888
    .jmp 2922,   -- 2889
    .jmp 2891,   -- 2890
    .load "st" (Ref.at "state" (.var "old")),   -- 2891
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2895,   -- 2892
    .prim "pause",   -- 2893
    .jmp 2921,   -- 2894
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2895
    .prim "preempt_disable",   -- 2896
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2897
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2898
    .br (.ne (.var "sv") (.var "tk")) 2903,   -- 2899
    .prim "pause",   -- 2900
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2901
    .jmp 2899,   -- 2902
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2903
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2904
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2910,   -- 2905
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2906
    .prim "preempt_enable",   -- 2907
    .jmp 2922,   -- 2908
    .jmp 2921,   -- 2909
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2910
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2911
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2912
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2913
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2914
    .load "st2" (Ref.at "state" (.var "self")),   -- 2915
    .br (.eq (.var "st2") (.lit 0)) 2920,   -- 2916
    .prim "pause",   -- 2917
    .load "st2" (Ref.at "state" (.var "self")),   -- 2918
    .jmp 2916,   -- 2919
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2920
    .jmp 2886,   -- 2921
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2922
    .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2923
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2924
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2925
    .br (.eq (.var "w") (.lit 0)) 2929,   -- 2926
    .jmp 2956,   -- 2927
    .jmp 2929,   -- 2928
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2929
    .prim "preempt_disable",   -- 2930
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2931
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2932
    .br (.ne (.var "sv") (.var "tk")) 2937,   -- 2933
    .prim "pause",   -- 2934
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2935
    .jmp 2933,   -- 2936
    .choose "more" (.lit 2),   -- 2937
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2938
    .br (.eq (.var "cnt") (.lit 0)) 2941,   -- 2939
    .jmp 2951,   -- 2940
    .choose "t" (.lit 9),   -- 2941
    .load "m" (Ref.at "onts" (.var "t")),   -- 2942
    .br (.ne (.var "m") (.var "l")) 2947,   -- 2943
    .choose "t" (.lit 9),   -- 2944
    .load "m" (Ref.at "onts" (.var "t")),   -- 2945
    .jmp 2943,   -- 2946
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2947
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2948
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2949
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2950
    .br (.eq (.var "more") (.lit 0)) 2954,   -- 2951
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2952
    .jmp 2954,   -- 2953
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2954
    .prim "preempt_enable",   -- 2955
    .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 2956
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2957
    .br (.ne (.var "sn") (.var "ov")) 2962,   -- 2958
    .assign "ov" (.var "sn"),   -- 2959
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2960
    .jmp 2958,   -- 2961
    .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 2962
    .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2963
    .br (.ne (.var "sn") (.var "ov")) 2968,   -- 2964
    .assign "ov" (.var "sn"),   -- 2965
    .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2966
    .jmp 2964,   -- 2967
    .assign "pr" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2968
    .jmp 3131,   -- 2969
    .assign "fdt" (.var "kT"),   -- 2970
    .assign "ra" (.var "kA"),   -- 2971
    .assign "rb" (.var "kB"),   -- 2972
    .assign "fa" (.var "kRd"),   -- 2973
    .assign "fb" (.var "kWr"),   -- 2974
    .assign "fd" (.var "ra"),   -- 2975
    .assign "f" (.var "fa"),   -- 2976
    .choose "cloexec" (.lit 2),   -- 2977
    .assign "l" (.var "fdt"),   -- 2978
    .assign "me" .cpu,   -- 2979
    .load "self" (Ref.at "current" (.var "me")),   -- 2980
    .br .tt 3017,   -- 2981
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2982
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2986,   -- 2983
    .jmp 3017,   -- 2984
    .jmp 2986,   -- 2985
    .load "st" (Ref.at "state" (.var "old")),   -- 2986
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2990,   -- 2987
    .prim "pause",   -- 2988
    .jmp 3016,   -- 2989
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2990
    .prim "preempt_disable",   -- 2991
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2992
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2993
    .br (.ne (.var "sv") (.var "tk")) 2998,   -- 2994
    .prim "pause",   -- 2995
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2996
    .jmp 2994,   -- 2997
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2998
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2999
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3005,   -- 3000
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3001
    .prim "preempt_enable",   -- 3002
    .jmp 3017,   -- 3003
    .jmp 3016,   -- 3004
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3005
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3006
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3007
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3008
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3009
    .load "st2" (Ref.at "state" (.var "self")),   -- 3010
    .br (.eq (.var "st2") (.lit 0)) 3015,   -- 3011
    .prim "pause",   -- 3012
    .load "st2" (Ref.at "state" (.var "self")),   -- 3013
    .jmp 3011,   -- 3014
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3015
    .jmp 2981,   -- 3016
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 3017
    .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 3018
    .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 3019
    .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 3020
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3021
    .load "w" (Ref.at "waiters" (.var "l")),   -- 3022
    .br (.eq (.var "w") (.lit 0)) 3026,   -- 3023
    .jmp 3053,   -- 3024
    .jmp 3026,   -- 3025
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3026
    .prim "preempt_disable",   -- 3027
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3028
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3029
    .br (.ne (.var "sv") (.var "tk")) 3034,   -- 3030
    .prim "pause",   -- 3031
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3032
    .jmp 3030,   -- 3033
    .choose "more" (.lit 2),   -- 3034
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3035
    .br (.eq (.var "cnt") (.lit 0)) 3038,   -- 3036
    .jmp 3048,   -- 3037
    .choose "t" (.lit 9),   -- 3038
    .load "m" (Ref.at "onts" (.var "t")),   -- 3039
    .br (.ne (.var "m") (.var "l")) 3044,   -- 3040
    .choose "t" (.lit 9),   -- 3041
    .load "m" (Ref.at "onts" (.var "t")),   -- 3042
    .jmp 3040,   -- 3043
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3044
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3045
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3046
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3047
    .br (.eq (.var "more") (.lit 0)) 3051,   -- 3048
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3049
    .jmp 3051,   -- 3050
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3051
    .prim "preempt_enable",   -- 3052
    .assign "fd" (.var "rb"),   -- 3053
    .assign "f" (.var "fb"),   -- 3054
    .choose "cloexec" (.lit 2),   -- 3055
    .assign "l" (.var "fdt"),   -- 3056
    .assign "me" .cpu,   -- 3057
    .load "self" (Ref.at "current" (.var "me")),   -- 3058
    .br .tt 3095,   -- 3059
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3060
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3064,   -- 3061
    .jmp 3095,   -- 3062
    .jmp 3064,   -- 3063
    .load "st" (Ref.at "state" (.var "old")),   -- 3064
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3068,   -- 3065
    .prim "pause",   -- 3066
    .jmp 3094,   -- 3067
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3068
    .prim "preempt_disable",   -- 3069
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3070
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3071
    .br (.ne (.var "sv") (.var "tk")) 3076,   -- 3072
    .prim "pause",   -- 3073
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3074
    .jmp 3072,   -- 3075
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3076
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3077
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3083,   -- 3078
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3079
    .prim "preempt_enable",   -- 3080
    .jmp 3095,   -- 3081
    .jmp 3094,   -- 3082
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3083
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3084
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3085
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3086
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3087
    .load "st2" (Ref.at "state" (.var "self")),   -- 3088
    .br (.eq (.var "st2") (.lit 0)) 3093,   -- 3089
    .prim "pause",   -- 3090
    .load "st2" (Ref.at "state" (.var "self")),   -- 3091
    .jmp 3089,   -- 3092
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3093
    .jmp 3059,   -- 3094
    .load "sl" (Ref.at "stor" (.var "fdt")),   -- 3095
    .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 3096
    .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 3097
    .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 3098
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3099
    .load "w" (Ref.at "waiters" (.var "l")),   -- 3100
    .br (.eq (.var "w") (.lit 0)) 3104,   -- 3101
    .jmp 3131,   -- 3102
    .jmp 3104,   -- 3103
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3104
    .prim "preempt_disable",   -- 3105
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3106
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3107
    .br (.ne (.var "sv") (.var "tk")) 3112,   -- 3108
    .prim "pause",   -- 3109
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3110
    .jmp 3108,   -- 3111
    .choose "more" (.lit 2),   -- 3112
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3113
    .br (.eq (.var "cnt") (.lit 0)) 3116,   -- 3114
    .jmp 3126,   -- 3115
    .choose "t" (.lit 9),   -- 3116
    .load "m" (Ref.at "onts" (.var "t")),   -- 3117
    .br (.ne (.var "m") (.var "l")) 3122,   -- 3118
    .choose "t" (.lit 9),   -- 3119
    .load "m" (Ref.at "onts" (.var "t")),   -- 3120
    .jmp 3118,   -- 3121
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3122
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3123
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3124
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3125
    .br (.eq (.var "more") (.lit 0)) 3129,   -- 3126
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3127
    .jmp 3129,   -- 3128
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3129
    .prim "preempt_enable",   -- 3130
    .jmp 3132,   -- 3131
    .jmp 3210,   -- 3132
    .br (.eq (.var "op") (.lit 15)) 3210,   -- 3133
    .br (.ne (.var "tab") (.lit 0)) 3209,   -- 3134
    .assign "fdt" (.var "tab"),   -- 3135
    .assign "l" (.var "fdt"),   -- 3136
    .assign "me" .cpu,   -- 3137
    .load "self" (Ref.at "current" (.var "me")),   -- 3138
    .br .tt 3175,   -- 3139
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3140
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3144,   -- 3141
    .jmp 3175,   -- 3142
    .jmp 3144,   -- 3143
    .load "st" (Ref.at "state" (.var "old")),   -- 3144
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3148,   -- 3145
    .prim "pause",   -- 3146
    .jmp 3174,   -- 3147
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3148
    .prim "preempt_disable",   -- 3149
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3150
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3151
    .br (.ne (.var "sv") (.var "tk")) 3156,   -- 3152
    .prim "pause",   -- 3153
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3154
    .jmp 3152,   -- 3155
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3156
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3157
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3163,   -- 3158
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3159
    .prim "preempt_enable",   -- 3160
    .jmp 3175,   -- 3161
    .jmp 3174,   -- 3162
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3163
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3164
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3165
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3166
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3167
    .load "st2" (Ref.at "state" (.var "self")),   -- 3168
    .br (.eq (.var "st2") (.lit 0)) 3173,   -- 3169
    .prim "pause",   -- 3170
    .load "st2" (Ref.at "state" (.var "self")),   -- 3171
    .jmp 3169,   -- 3172
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3173
    .jmp 3139,   -- 3174
    .load "r" (Ref.at "cap" (.var "fdt")),   -- 3175
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3176
    .load "w" (Ref.at "waiters" (.var "l")),   -- 3177
    .br (.eq (.var "w") (.lit 0)) 3181,   -- 3178
    .jmp 3208,   -- 3179
    .jmp 3181,   -- 3180
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3181
    .prim "preempt_disable",   -- 3182
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3183
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3184
    .br (.ne (.var "sv") (.var "tk")) 3189,   -- 3185
    .prim "pause",   -- 3186
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3187
    .jmp 3185,   -- 3188
    .choose "more" (.lit 2),   -- 3189
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3190
    .br (.eq (.var "cnt") (.lit 0)) 3193,   -- 3191
    .jmp 3203,   -- 3192
    .choose "t" (.lit 9),   -- 3193
    .load "m" (Ref.at "onts" (.var "t")),   -- 3194
    .br (.ne (.var "m") (.var "l")) 3199,   -- 3195
    .choose "t" (.lit 9),   -- 3196
    .load "m" (Ref.at "onts" (.var "t")),   -- 3197
    .jmp 3195,   -- 3198
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3199
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3200
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3201
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3202
    .br (.eq (.var "more") (.lit 0)) 3206,   -- 3203
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3204
    .jmp 3206,   -- 3205
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3206
    .prim "preempt_enable",   -- 3207
    .jmp 3209,   -- 3208
    .jmp 3210,   -- 3209
    .jmp 2   -- 3210
  ]

set_option maxRecDepth 200000 in
theorem progC_eq : progC = progCL := by decide

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap progP = true := by decide

/-- `simOK`'s test at one concrete pc, over the literals. -/
def simAt (p : Nat) : Bool :=
  match progCL[p]? with
  | some ins => stutterOK rmap p ins || matchOK rmap progPL p ins
  | none => true

/-- A chunk's check, run down the chunk (model/Trie.lean). -/
theorem all_simAt (lo n : Nat)
    (h : seqAll (fun p ins => stutterOK rmap p ins || matchOK rmap progPL p ins) lo
      ((progCL.drop lo).take n) = true) : (List.range' lo n).all simAt = true :=
  all_range'_seq (L := progCL) (f := fun p ins => stutterOK rmap p ins || matchOK rmap progPL p ins)
    (fun p a hc => by simp only [simAt, hc]) (fun p hc => by simp only [simAt, hc]) h

/-- A chunk: down the list, the pc map read from its trie. -/
macro "sim_chunk" : tactic =>
  `(tactic| (refine all_simAt _ _ ?_; simp only [rmap_eq]; decide +kernel))

set_option maxRecDepth 100000 in
theorem sim_chunk0 : (List.range' 0 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk1 : (List.range' 100 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk2 : (List.range' 200 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk3 : (List.range' 300 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk4 : (List.range' 400 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk5 : (List.range' 500 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk6 : (List.range' 600 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk7 : (List.range' 700 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk8 : (List.range' 800 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk9 : (List.range' 900 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk10 : (List.range' 1000 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk11 : (List.range' 1100 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk12 : (List.range' 1200 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk13 : (List.range' 1300 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk14 : (List.range' 1400 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk15 : (List.range' 1500 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk16 : (List.range' 1600 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk17 : (List.range' 1700 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk18 : (List.range' 1800 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk19 : (List.range' 1900 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk20 : (List.range' 2000 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk21 : (List.range' 2100 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk22 : (List.range' 2200 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk23 : (List.range' 2300 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk24 : (List.range' 2400 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk25 : (List.range' 2500 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk26 : (List.range' 2600 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk27 : (List.range' 2700 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk28 : (List.range' 2800 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk29 : (List.range' 2900 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk30 : (List.range' 3000 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk31 : (List.range' 3100 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_chunk32 : (List.range' 3200 11).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progP = true := by
  rw [progC_eq, progP_eq]
  unfold simOK
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 3211 := by
    have := List.mem_range.1 hp
    have e : progCL.length = 3211 := by decide +kernel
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
  by_cases h13 : p < 1400
  · exact List.all_eq_true.1 sim_chunk13 p (hmem 1300 100 (by omega) (by omega))
  by_cases h14 : p < 1500
  · exact List.all_eq_true.1 sim_chunk14 p (hmem 1400 100 (by omega) (by omega))
  by_cases h15 : p < 1600
  · exact List.all_eq_true.1 sim_chunk15 p (hmem 1500 100 (by omega) (by omega))
  by_cases h16 : p < 1700
  · exact List.all_eq_true.1 sim_chunk16 p (hmem 1600 100 (by omega) (by omega))
  by_cases h17 : p < 1800
  · exact List.all_eq_true.1 sim_chunk17 p (hmem 1700 100 (by omega) (by omega))
  by_cases h18 : p < 1900
  · exact List.all_eq_true.1 sim_chunk18 p (hmem 1800 100 (by omega) (by omega))
  by_cases h19 : p < 2000
  · exact List.all_eq_true.1 sim_chunk19 p (hmem 1900 100 (by omega) (by omega))
  by_cases h20 : p < 2100
  · exact List.all_eq_true.1 sim_chunk20 p (hmem 2000 100 (by omega) (by omega))
  by_cases h21 : p < 2200
  · exact List.all_eq_true.1 sim_chunk21 p (hmem 2100 100 (by omega) (by omega))
  by_cases h22 : p < 2300
  · exact List.all_eq_true.1 sim_chunk22 p (hmem 2200 100 (by omega) (by omega))
  by_cases h23 : p < 2400
  · exact List.all_eq_true.1 sim_chunk23 p (hmem 2300 100 (by omega) (by omega))
  by_cases h24 : p < 2500
  · exact List.all_eq_true.1 sim_chunk24 p (hmem 2400 100 (by omega) (by omega))
  by_cases h25 : p < 2600
  · exact List.all_eq_true.1 sim_chunk25 p (hmem 2500 100 (by omega) (by omega))
  by_cases h26 : p < 2700
  · exact List.all_eq_true.1 sim_chunk26 p (hmem 2600 100 (by omega) (by omega))
  by_cases h27 : p < 2800
  · exact List.all_eq_true.1 sim_chunk27 p (hmem 2700 100 (by omega) (by omega))
  by_cases h28 : p < 2900
  · exact List.all_eq_true.1 sim_chunk28 p (hmem 2800 100 (by omega) (by omega))
  by_cases h29 : p < 3000
  · exact List.all_eq_true.1 sim_chunk29 p (hmem 2900 100 (by omega) (by omega))
  by_cases h30 : p < 3100
  · exact List.all_eq_true.1 sim_chunk30 p (hmem 3000 100 (by omega) (by omega))
  by_cases h31 : p < 3200
  · exact List.all_eq_true.1 sim_chunk31 p (hmem 3100 100 (by omega) (by omega))
  · exact List.all_eq_true.1 sim_chunk32 p (hmem 3200 11 (by omega) (by omega))

/-! ## The theorems, read off the concrete program -/

/-- Every state the concrete program reaches is, through the map, one
the program over the lock's specification reaches. -/
theorem refines {s : Sys n} (h : Reach progC (init n) s) :
    ∃ sP, Reach progP (init n) sP ∧ (∀ w i, rmap.keepW w = true → s.g w i = sP.g w i) ∧
      ∀ c, rmap.abs (s.cpu c) = rmap.proj (sP.cpu c) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  exact ⟨s', hr, fun w i hw => refines_word rmap he hw i, fun c => congrArg (fun t => t.cpu c) he⟩

/-- **The concrete program through its tables.** Every state it
reaches stands, through the lock's pc map and then through each
table's storage and size, beside a state of the logical program,
which has the invariant: the kept words that are not a table's or a
storage's are the same, and a table's slot, flag and mark there is
the word of its storage here, below its size. -/
theorem c_view {s : Sys n} (h : Reach progC (init n) s) :
    ∃ sA : Sys n, Inv sA ∧
      (∀ w, rmap.keepW w = true → ¬ isP w → ∀ i, s.g w i = sA.g w i) ∧
      ∀ lw pw, chan lw pw → ∀ t j, j < 1024 → sA.g lw (t * 1024 + j) = viewAt s.g pw t j := by
  obtain ⟨sP, hr, hw, -⟩ := refines h
  obtain ⟨sA, hi, -, ho, hv⟩ := p_view hr
  refine ⟨sA, hi, fun w hk hp i => ?_, fun lw pw hc t j hj => ?_⟩
  · rw [hw w i hk]
    refine ho w (fun hl => ?_) hp i
    rcases hl with e | e | e <;> (rw [e] at hk; exact absurd hk (by decide))
  · rw [hv lw pw hc t j hj]
    have e1 : rmap.keepW pw = true := by
      rcases hc with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> (rw [e]; decide)
    unfold viewAt
    rw [hw "stor" _ (by decide), hw "cap" _ (by decide), hw pw _ e1]

/-- A table's storage is out. -/
theorem c_storage_out {s : Sys n} (h : Reach progC (init n) s) (t : Nat) (h0 : s.g "stor" t ≠ 0) :
    s.g "slive" (s.g "stor" t) = 1 := by
  obtain ⟨sP, hr, hw, -⟩ := refines h
  rw [hw "stor" _ (by decide)] at h0 ⊢
  rw [hw "slive" _ (by decide)]
  exact p_storage_out hr t h0

/-- No two tables have one storage. -/
theorem c_storage_one_table {s : Sys n} (h : Reach progC (init n) s) {t t' : Nat} (hne : t ≠ t')
    (h0 : s.g "stor" t ≠ 0) : s.g "stor" t ≠ s.g "stor" t' := by
  obtain ⟨sP, hr, hw, -⟩ := refines h
  rw [hw "stor" _ (by decide)] at h0 ⊢
  rw [hw "stor" _ (by decide)]
  exact p_storage_one_table hr hne h0

/-- A table with a share has one of the two sizes and a storage. -/
theorem c_sized {s : Sys n} (h : Reach progC (init n) s) (t : Nat) (ht : 1 ≤ t) (hr : 1 ≤ s.g "refs" t) :
    (s.g "cap" t = 64 ∨ s.g "cap" t = 1024) ∧ s.g "stor" t ≠ 0 := by
  obtain ⟨sP, hrp, hw, -⟩ := refines h
  rw [hw "refs" _ (by decide)] at hr
  rw [hw "cap" _ (by decide), hw "stor" _ (by decide)]
  exact p_sized hrp t ht hr

/-- A reserved slot of a table's storage names no file. -/
theorem c_reserved_empty {s : Sys n} (h : Reach progC (init n) s) (t j : Nat) (h0 : s.g "stor" t ≠ 0)
    (hj : j < s.g "cap" t) (hj' : j < 1024) (hr : s.g "prsv" (s.g "stor" t * 1024 + j) ≠ 0) :
    s.g "pslot" (s.g "stor" t * 1024 + j) = 0 := by
  obtain ⟨sP, hrp, hw, -⟩ := refines h
  rw [hw "stor" _ (by decide)] at h0 hr ⊢
  rw [hw "cap" _ (by decide)] at hj
  rw [hw "prsv" _ (by decide)] at hr
  rw [hw "pslot" _ (by decide)]
  exact p_reserved_empty hrp t j h0 hj hj' hr

/-- info: 'Files.Fdg.refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refines
/-- info: 'Files.Fdg.c_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c_view
/-- info: 'Files.Fdg.c_reserved_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c_reserved_empty

end Files.Fdg
