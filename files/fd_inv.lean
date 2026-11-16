-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fd_w1
import files.fd_w2
import files.fd_w3
import files.fd_w4
import files.fd_w5
import files.fd_w6
import files.fd_w7
import files.fd_w8
import files.fd_w9
import model.Trie

/-!
# files/fd_inv.lean

The step theorem over files/fd.lean's invariant, assembled from its
windows (files/fd_w1.lean to fd_w9.lean), lifted to every reachable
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
  by_cases h15 : (s.cpu k).pc < 480
  · exact inv_step_w15 s k v h (by omega) h15
  by_cases h16 : (s.cpu k).pc < 510
  · exact inv_step_w16 s k v h (by omega) h16
  by_cases h17 : (s.cpu k).pc < 540
  · exact inv_step_w17 s k v h (by omega) h17
  by_cases h18 : (s.cpu k).pc < 570
  · exact inv_step_w18 s k v h (by omega) h18
  by_cases h19 : (s.cpu k).pc < 600
  · exact inv_step_w19 s k v h (by omega) h19
  by_cases h20 : (s.cpu k).pc < 630
  · exact inv_step_w20 s k v h (by omega) h20
  by_cases h21 : (s.cpu k).pc < 660
  · exact inv_step_w21 s k v h (by omega) h21
  by_cases h22 : (s.cpu k).pc < 690
  · exact inv_step_w22 s k v h (by omega) h22
  by_cases h23 : (s.cpu k).pc < 720
  · exact inv_step_w23 s k v h (by omega) h23
  by_cases h24 : (s.cpu k).pc < 750
  · exact inv_step_w24 s k v h (by omega) h24
  by_cases h25 : (s.cpu k).pc < 780
  · exact inv_step_w25 s k v h (by omega) h25
  · exact inv_step_w26 s k v h (by omega)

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
   444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462,
   463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 478, 478, 478, 478, 478,
   478, 473, 474, 474, 474, 474, 474, 474, 474, 474, 475, 476, 476, 476, 478, 478, 478, 478, 478,
   478, 478, 478, 478, 478, 478, 478, 478, 479, 480, 481, 482, 483, 484, 484, 484, 484, 484, 484,
   484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484,
   484, 484, 484, 484, 484, 484, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496,
   497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 508, 508, 508, 508, 508, 508, 503, 504, 504,
   504, 504, 504, 504, 504, 504, 505, 506, 506, 506, 508, 508, 508, 508, 508, 508, 508, 508, 508,
   508, 508, 508, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 517, 517, 517, 517, 517, 517,
   517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517,
   517, 517, 517, 517, 517, 517, 518, 519, 520, 521, 522, 523, 523, 523, 523, 523, 523, 523, 523,
   523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523,
   523, 523, 523, 523, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537,
   538, 539, 540, 541, 542, 543, 545, 545, 545, 545, 545, 545, 540, 541, 541, 541, 541, 541, 541,
   541, 541, 542, 543, 543, 543, 545, 545, 545, 545, 545, 545, 545, 545, 545, 545, 545, 545, 545,
   546, 547, 548, 549, 550, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551,
   551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 552,
   553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 564, 564, 564, 564, 564, 564, 559, 560, 560,
   560, 560, 560, 560, 560, 560, 561, 562, 562, 562, 564, 564, 564, 564, 564, 564, 564, 564, 564,
   564, 564, 564, 564, 565, 566, 567, 568, 569, 570, 571, 571, 571, 571, 571, 571, 571, 571, 571,
   571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571,
   571, 571, 571, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586,
   587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605,
   606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624,
   626, 626, 626, 626, 626, 626, 621, 622, 622, 622, 622, 622, 622, 622, 622, 623, 624, 624, 624,
   626, 626, 626, 626, 626, 626, 626, 626, 626, 626, 626, 626, 626, 627, 628, 629, 630, 631, 632,
   633, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634,
   634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 635, 636, 637, 638, 639,
   640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640,
   640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 641, 642, 643, 644, 645, 646,
   647, 648, 649, 650, 651, 652, 653, 655, 655, 655, 655, 655, 655, 650, 651, 651, 651, 651, 651,
   651, 651, 651, 652, 653, 653, 653, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655,
   655, 656, 657, 658, 659, 660, 661, 662, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663,
   663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663,
   663, 663, 664, 665, 666, 667, 668, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669,
   669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669,
   669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687,
   689, 689, 689, 689, 689, 689, 684, 685, 685, 685, 685, 685, 685, 685, 685, 686, 687, 687, 687,
   689, 689, 689, 689, 689, 689, 689, 689, 689, 689, 689, 689, 689, 690, 691, 692, 692, 692, 692,
   692, 692, 692, 692, 692, 692, 692, 692, 692, 692, 692, 692, 692, 692, 692, 692, 692, 692, 692,
   692, 692, 692, 692, 692, 692, 692, 692, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702,
   703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721,
   722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 737, 737, 737, 737, 737,
   737, 732, 733, 733, 733, 733, 733, 733, 733, 733, 734, 735, 735, 735, 737, 737, 737, 737, 737,
   737, 737, 737, 737, 737, 737, 737, 737, 738, 739, 740, 740, 740, 740, 740, 740, 740, 740, 740,
   740, 740, 740, 740, 740, 740, 740, 740, 740, 740, 740, 740, 740, 740, 740, 740, 740, 740, 740,
   740, 740, 740, 740, 741, 742, 743, 744, 745, 746, 747, 749, 749, 749, 749, 749, 749, 744, 745,
   745, 745, 745, 745, 745, 745, 745, 746, 747, 747, 747, 749, 749, 749, 749, 749, 749, 749, 749,
   749, 749, 749, 749, 749, 750, 751, 752, 752, 752, 752, 752, 752, 752, 752, 752, 752, 752, 752,
   752, 752, 752, 752, 752, 752, 752, 752, 752, 752, 752, 752, 752, 752, 752, 752, 752, 752, 752,
   752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770,
   771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 782, 782, 782, 782, 782, 782, 777, 778, 778,
   778, 778, 778, 778, 778, 778, 779, 780, 780, 780, 782, 782, 782, 782, 782, 782, 782, 782, 782,
   782, 782, 782, 782, 783, 784, 785, 786, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787,
   787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787,
   787, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 798, 798, 798, 798, 798, 798, 793, 794,
   794, 794, 794, 794, 794, 794, 794, 795, 796, 796, 796, 798, 798, 798, 798, 798, 798, 798, 798,
   798, 798, 798, 798, 798, 799, 800, 801, 802, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803,
   803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803,
   803, 803, 803, 804, 805]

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
                      x == "rv" || x == "ra" || x == "rb" || x == "two" || x == "go" ||
                      x == "hf" || x == "cmd" || x == "rf" || x == "fa" || x == "fb" || x == "pr" || x == "fl" ||
                      x == "kT" || x == "kA" || x == "kB" || x == "kRd" || x == "kWr"
    φ := fun p => phiTable.getD p 806 }

/-- `phiTable` as a trie (model/Trie.lean), so the kernel reads the pc
map in a dozen steps and not by a walk down the table at every pc of
the check below. Printed by `#eval IO.println (Tr.ofList
phiTable.toArray).src`; `phiT_ok` is the check that it is the
table. -/
def phiT : Tr Nat :=
  (.node (some 0) (.node (some 1) (.node (some 3) (.node (some 7) (.node (some 15) (.node (some
  31) (.node (some 39) (.node (some 66) (.node (some 116) (.node (some 199) (.node (some 335)
  (.node (some 685) .nil .nil) .nil) (.node (some 523) .nil .nil)) (.node (some 272) (.node (some
  409) (.node (some 774) .nil .nil) .nil) (.node (some 626) .nil .nil))) (.node (some 158) (.node
  (some 241) (.node (some 371) (.node (some 738) .nil .nil) .nil) (.node (some 562) .nil .nil))
  (.node (some 304) (.node (some 484) (.node (some 803) .nil .nil) .nil) (.node (some 651) .nil
  .nil)))) (.node (some 101) (.node (some 138) (.node (some 208) (.node (some 361) (.node (some
  704) .nil .nil) .nil) (.node (some 542) .nil .nil)) (.node (some 290) (.node (some 456) (.node
  (some 787) .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 172) (.node (some 247)
  (.node (some 389) (.node (some 749) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node (some
  321) (.node (some 506) .nil .nil) (.node (some 668) .nil .nil))))) (.node (some 52) (.node (some
  98) (.node (some 134) (.node (some 204) (.node (some 351) (.node (some 692) .nil .nil) .nil)
  (.node (some 527) .nil .nil)) (.node (some 279) (.node (some 424) (.node (some 782) .nil .nil)
  .nil) (.node (some 631) .nil .nil))) (.node (some 167) (.node (some 243) (.node (some 378)
  (.node (some 740) .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node (some 315) (.node (some
  491) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some
  215) (.node (some 366) (.node (some 737) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node
  (some 298) (.node (some 474) (.node (some 794) .nil .nil) .nil) (.node (some 640) .nil .nil)))
  (.node (some 191) (.node (some 261) (.node (some 396) (.node (some 752) .nil .nil) .nil) (.node
  (some 597) .nil .nil)) (.node (some 329) (.node (some 517) .nil .nil) (.node (some 669) .nil
  .nil)))))) (.node (some 35) (.node (some 49) (.node (some 82) (.node (some 118) (.node (some
  199) (.node (some 335) (.node (some 689) .nil .nil) .nil) (.node (some 523) .nil .nil)) (.node
  (some 272) (.node (some 409) (.node (some 778) .nil .nil) .nil) (.node (some 626) .nil .nil)))
  (.node (some 162) (.node (some 239) (.node (some 375) (.node (some 740) .nil .nil) .nil) (.node
  (some 561) .nil .nil)) (.node (some 304) (.node (some 484) (.node (some 803) .nil .nil) .nil)
  (.node (some 655) .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some 215) (.node
  (some 366) (.node (some 720) .nil .nil) .nil) (.node (some 545) .nil .nil)) (.node (some 297)
  (.node (some 472) (.node (some 793) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some
  188) (.node (some 260) (.node (some 392) (.node (some 752) .nil .nil) .nil) (.node (some 581)
  .nil .nil)) (.node (some 329) (.node (some 509) .nil .nil) (.node (some 669) .nil .nil)))))
  (.node (some 52) (.node (some 97) (.node (some 134) (.node (some 204) (.node (some 357) (.node
  (some 692) .nil .nil) .nil) (.node (some 543) .nil .nil)) (.node (some 285) (.node (some 440)
  (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 167) (.node (some
  247) (.node (some 378) (.node (some 745) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node
  (some 317) (.node (some 508) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 116) (.node
  (some 153) (.node (some 225) (.node (some 370) (.node (some 735) .nil .nil) .nil) (.node (some
  551) .nil .nil)) (.node (some 298) (.node (some 478) (.node (some 798) .nil .nil) .nil) (.node
  (some 649) .nil .nil))) (.node (some 195) (.node (some 265) (.node (some 407) (.node (some 758)
  .nil .nil) .nil) (.node (some 613) .nil .nil)) (.node (some 334) (.node (some 517) .nil .nil)
  (.node (some 685) .nil .nil))))))) (.node (some 23) (.node (some 39) (.node (some 41) (.node
  (some 74) (.node (some 116) (.node (some 199) (.node (some 335) (.node (some 689) .nil .nil)
  .nil) (.node (some 523) .nil .nil)) (.node (some 272) (.node (some 409) (.node (some 782) .nil
  .nil) .nil) (.node (some 622) .nil .nil))) (.node (some 160) (.node (some 237) (.node (some 375)
  (.node (some 740) .nil .nil) .nil) (.node (some 560) .nil .nil)) (.node (some 304) (.node (some
  484) (.node (some 803) .nil .nil) .nil) (.node (some 655) .nil .nil)))) (.node (some 108) (.node
  (some 144) (.node (some 215) (.node (some 361) (.node (some 712) .nil .nil) .nil) (.node (some
  545) .nil .nil)) (.node (some 290) (.node (some 464) (.node (some 787) .nil .nil) .nil) (.node
  (some 640) .nil .nil))) (.node (some 180) (.node (some 252) (.node (some 396) (.node (some 749)
  .nil .nil) .nil) (.node (some 573) .nil .nil)) (.node (some 325) (.node (some 508) .nil .nil)
  (.node (some 669) .nil .nil))))) (.node (some 52) (.node (some 96) (.node (some 138) (.node
  (some 204) (.node (some 359) (.node (some 692) .nil .nil) .nil) (.node (some 535) .nil .nil))
  (.node (some 287) (.node (some 432) (.node (some 784) .nil .nil) .nil) (.node (some 634) .nil
  .nil))) (.node (some 167) (.node (some 247) (.node (some 378) (.node (some 747) .nil .nil) .nil)
  (.node (some 571) .nil .nil)) (.node (some 321) (.node (some 499) .nil .nil) (.node (some 663)
  .nil .nil)))) (.node (some 110) (.node (some 145) (.node (some 217) (.node (some 366) (.node
  (some 733) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some 478)
  (.node (some 798) .nil .nil) .nil) (.node (some 641) .nil .nil))) (.node (some 193) (.node (some
  265) (.node (some 399) (.node (some 752) .nil .nil) .nil) (.node (some 605) .nil .nil)) (.node
  (some 329) (.node (some 517) .nil .nil) (.node (some 677) .nil .nil)))))) (.node (some 37)
  (.node (some 52) (.node (some 90) (.node (some 126) (.node (some 199) (.node (some 343) (.node
  (some 692) .nil .nil) .nil) (.node (some 523) .nil .nil)) (.node (some 272) (.node (some 416)
  (.node (some 780) .nil .nil) .nil) (.node (some 626) .nil .nil))) (.node (some 163) (.node (some
  241) (.node (some 378) (.node (some 740) .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node
  (some 307) (.node (some 484) (.node (some 804) .nil .nil) .nil) (.node (some 659) .nil .nil))))
  (.node (some 110) (.node (some 144) (.node (some 215) (.node (some 366) (.node (some 728) .nil
  .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some 478) (.node (some 798)
  .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 195) (.node (some 265) (.node (some
  394) (.node (some 752) .nil .nil) .nil) (.node (some 589) .nil .nil)) (.node (some 329) (.node
  (some 517) .nil .nil) (.node (some 669) .nil .nil))))) (.node (some 58) (.node (some 101) (.node
  (some 138) (.node (some 204) (.node (some 358) (.node (some 696) .nil .nil) .nil) (.node (some
  541) .nil .nil)) (.node (some 286) (.node (some 448) (.node (some 787) .nil .nil) .nil) (.node
  (some 634) .nil .nil))) (.node (some 167) (.node (some 247) (.node (some 381) (.node (some 746)
  .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node (some 321) (.node (some 504) .nil .nil)
  (.node (some 663) .nil .nil)))) (.node (some 116) (.node (some 162) (.node (some 233) (.node
  (some 375) (.node (some 737) .nil .nil) .nil) (.node (some 554) .nil .nil)) (.node (some 304)
  (.node (some 482) (.node (some 803) .nil .nil) .nil) (.node (some 655) .nil .nil))) (.node (some
  198) (.node (some 270) (.node (some 409) (.node (some 766) .nil .nil) .nil) (.node (some 621)
  .nil .nil)) (.node (some 335) (.node (some 518) .nil .nil) (.node (some 689) .nil .nil))))))))
  (.node (some 11) (.node (some 19) (.node (some 35) (.node (some 39) (.node (some 70) (.node
  (some 116) (.node (some 199) (.node (some 335) (.node (some 687) .nil .nil) .nil) (.node (some
  523) .nil .nil)) (.node (some 272) (.node (some 409) (.node (some 778) .nil .nil) .nil) (.node
  (some 622) .nil .nil))) (.node (some 158) (.node (some 241) (.node (some 373) (.node (some 740)
  .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node (some 304) (.node (some 484) (.node (some
  803) .nil .nil) .nil) (.node (some 652) .nil .nil)))) (.node (some 104) (.node (some 140) (.node
  (some 212) (.node (some 361) (.node (some 708) .nil .nil) .nil) (.node (some 545) .nil .nil))
  (.node (some 290) (.node (some 460) (.node (some 787) .nil .nil) .nil) (.node (some 636) .nil
  .nil))) (.node (some 176) (.node (some 248) (.node (some 393) (.node (some 749) .nil .nil) .nil)
  (.node (some 571) .nil .nil)) (.node (some 321) (.node (some 508) .nil .nil) (.node (some 669)
  .nil .nil))))) (.node (some 52) (.node (some 101) (.node (some 138) (.node (some 204) (.node
  (some 355) (.node (some 692) .nil .nil) .nil) (.node (some 531) .nil .nil)) (.node (some 283)
  (.node (some 428) (.node (some 782) .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some
  167) (.node (some 247) (.node (some 378) (.node (some 743) .nil .nil) .nil) (.node (some 568)
  .nil .nil)) (.node (some 319) (.node (some 495) .nil .nil) (.node (some 663) .nil .nil))))
  (.node (some 110) (.node (some 144) (.node (some 215) (.node (some 366) (.node (some 737) .nil
  .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some 475) (.node (some 796)
  .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 191) (.node (some 263) (.node (some
  396) (.node (some 752) .nil .nil) .nil) (.node (some 601) .nil .nil)) (.node (some 329) (.node
  (some 517) .nil .nil) (.node (some 673) .nil .nil)))))) (.node (some 35) (.node (some 52) (.node
  (some 86) (.node (some 122) (.node (some 199) (.node (some 339) (.node (some 691) .nil .nil)
  .nil) (.node (some 523) .nil .nil)) (.node (some 272) (.node (some 412) (.node (some 778) .nil
  .nil) .nil) (.node (some 626) .nil .nil))) (.node (some 162) (.node (some 241) (.node (some 376)
  (.node (some 740) .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node (some 304) (.node (some
  484) (.node (some 803) .nil .nil) .nil) (.node (some 655) .nil .nil)))) (.node (some 110) (.node
  (some 144) (.node (some 215) (.node (some 366) (.node (some 724) .nil .nil) .nil) (.node (some
  549) .nil .nil)) (.node (some 298) (.node (some 476) (.node (some 798) .nil .nil) .nil) (.node
  (some 640) .nil .nil))) (.node (some 192) (.node (some 265) (.node (some 392) (.node (some 752)
  .nil .nil) .nil) (.node (some 585) .nil .nil)) (.node (some 329) (.node (some 513) .nil .nil)
  (.node (some 669) .nil .nil))))) (.node (some 54) (.node (some 99) (.node (some 136) (.node
  (some 204) (.node (some 357) (.node (some 692) .nil .nil) .nil) (.node (some 545) .nil .nil))
  (.node (some 286) (.node (some 444) (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil
  .nil))) (.node (some 167) (.node (some 247) (.node (some 378) (.node (some 745) .nil .nil) .nil)
  (.node (some 571) .nil .nil)) (.node (some 318) (.node (some 508) .nil .nil) (.node (some 663)
  .nil .nil)))) (.node (some 116) (.node (some 157) (.node (some 229) (.node (some 375) (.node
  (some 737) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 302) (.node (some 478)
  (.node (some 799) .nil .nil) .nil) (.node (some 653) .nil .nil))) (.node (some 195) (.node (some
  266) (.node (some 409) (.node (some 762) .nil .nil) .nil) (.node (some 617) .nil .nil)) (.node
  (some 335) (.node (some 517) .nil .nil) (.node (some 689) .nil .nil))))))) (.node (some 27)
  (.node (some 39) (.node (some 45) (.node (some 78) (.node (some 116) (.node (some 199) (.node
  (some 335) (.node (some 689) .nil .nil) .nil) (.node (some 523) .nil .nil)) (.node (some 272)
  (.node (some 409) (.node (some 782) .nil .nil) .nil) (.node (some 624) .nil .nil))) (.node (some
  162) (.node (some 237) (.node (some 375) (.node (some 740) .nil .nil) .nil) (.node (some 560)
  .nil .nil)) (.node (some 304) (.node (some 484) (.node (some 803) .nil .nil) .nil) (.node (some
  655) .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some 215) (.node (some 365)
  (.node (some 716) .nil .nil) .nil) (.node (some 545) .nil .nil)) (.node (some 293) (.node (some
  468) (.node (some 789) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 184) (.node
  (some 256) (.node (some 391) (.node (some 752) .nil .nil) .nil) (.node (some 577) .nil .nil))
  (.node (some 329) (.node (some 508) .nil .nil) (.node (some 669) .nil .nil))))) (.node (some 52)
  (.node (some 97) (.node (some 134) (.node (some 204) (.node (some 361) (.node (some 692) .nil
  .nil) .nil) (.node (some 539) .nil .nil)) (.node (some 290) (.node (some 436) (.node (some 787)
  .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 167) (.node (some 247) (.node (some
  378) (.node (some 749) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node (some 317) (.node
  (some 503) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 113) (.node (some 149) (.node
  (some 221) (.node (some 366) (.node (some 733) .nil .nil) .nil) (.node (some 551) .nil .nil))
  (.node (some 298) (.node (some 478) (.node (some 798) .nil .nil) .nil) (.node (some 645) .nil
  .nil))) (.node (some 195) (.node (some 265) (.node (some 403) (.node (some 754) .nil .nil) .nil)
  (.node (some 609) .nil .nil)) (.node (some 330) (.node (some 517) .nil .nil) (.node (some 681)
  .nil .nil)))))) (.node (some 39) (.node (some 52) (.node (some 94) (.node (some 130) (.node
  (some 203) (.node (some 347) (.node (some 692) .nil .nil) .nil) (.node (some 523) .nil .nil))
  (.node (some 275) (.node (some 420) (.node (some 782) .nil .nil) .nil) (.node (some 627) .nil
  .nil))) (.node (some 167) (.node (some 241) (.node (some 378) (.node (some 740) .nil .nil) .nil)
  (.node (some 564) .nil .nil)) (.node (some 311) (.node (some 487) .nil .nil) (.node (some 663)
  .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some 215) (.node (some 366) (.node
  (some 732) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some 474)
  (.node (some 794) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 190) (.node (some
  261) (.node (some 396) (.node (some 752) .nil .nil) .nil) (.node (some 593) .nil .nil)) (.node
  (some 329) (.node (some 517) .nil .nil) (.node (some 669) .nil .nil))))) (.node (some 62) (.node
  (some 101) (.node (some 138) (.node (some 204) (.node (some 361) (.node (some 700) .nil .nil)
  .nil) (.node (some 541) .nil .nil)) (.node (some 288) (.node (some 452) (.node (some 787) .nil
  .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 168) (.node (some 247) (.node (some 385)
  (.node (some 749) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node (some 321) (.node (some
  504) .nil .nil) (.node (some 664) .nil .nil)))) (.node (some 116) (.node (some 162) (.node (some
  237) (.node (some 371) (.node (some 737) .nil .nil) .nil) (.node (some 558) .nil .nil)) (.node
  (some 304) (.node (some 484) (.node (some 803) .nil .nil) .nil) (.node (some 651) .nil .nil)))
  (.node (some 199) (.node (some 272) (.node (some 409) (.node (some 770) .nil .nil) .nil) (.node
  (some 626) .nil .nil)) (.node (some 335) (.node (some 522) .nil .nil) (.node (some 685) .nil
  .nil))))))))) (.node (some 5) (.node (some 9) (.node (some 17) (.node (some 33) (.node (some 39)
  (.node (some 68) (.node (some 116) (.node (some 199) (.node (some 335) (.node (some 686) .nil
  .nil) .nil) (.node (some 523) .nil .nil)) (.node (some 272) (.node (some 409) (.node (some 776)
  .nil .nil) .nil) (.node (some 621) .nil .nil))) (.node (some 158) (.node (some 241) (.node (some
  371) (.node (some 740) .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node (some 304) (.node
  (some 484) (.node (some 803) .nil .nil) .nil) (.node (some 651) .nil .nil)))) (.node (some 102)
  (.node (some 138) (.node (some 210) (.node (some 361) (.node (some 706) .nil .nil) .nil) (.node
  (some 543) .nil .nil)) (.node (some 290) (.node (some 458) (.node (some 787) .nil .nil) .nil)
  (.node (some 634) .nil .nil))) (.node (some 174) (.node (some 247) (.node (some 391) (.node
  (some 749) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node (some 321) (.node (some 506)
  .nil .nil) (.node (some 669) .nil .nil))))) (.node (some 52) (.node (some 101) (.node (some 136)
  (.node (some 204) (.node (some 353) (.node (some 692) .nil .nil) .nil) (.node (some 529) .nil
  .nil)) (.node (some 281) (.node (some 426) (.node (some 782) .nil .nil) .nil) (.node (some 633)
  .nil .nil))) (.node (some 167) (.node (some 245) (.node (some 378) (.node (some 741) .nil .nil)
  .nil) (.node (some 566) .nil .nil)) (.node (some 317) (.node (some 493) .nil .nil) (.node (some
  663) .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some 215) (.node (some 366)
  (.node (some 737) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some
  474) (.node (some 794) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 191) (.node
  (some 261) (.node (some 396) (.node (some 752) .nil .nil) .nil) (.node (some 599) .nil .nil))
  (.node (some 329) (.node (some 517) .nil .nil) (.node (some 671) .nil .nil)))))) (.node (some
  35) (.node (some 51) (.node (some 84) (.node (some 120) (.node (some 199) (.node (some 337)
  (.node (some 689) .nil .nil) .nil) (.node (some 523) .nil .nil)) (.node (some 272) (.node (some
  410) (.node (some 778) .nil .nil) .nil) (.node (some 626) .nil .nil))) (.node (some 162) (.node
  (some 241) (.node (some 375) (.node (some 740) .nil .nil) .nil) (.node (some 562) .nil .nil))
  (.node (some 304) (.node (some 484) (.node (some 803) .nil .nil) .nil) (.node (some 655) .nil
  .nil)))) (.node (some 110) (.node (some 144) (.node (some 215) (.node (some 366) (.node (some
  722) .nil .nil) .nil) (.node (some 547) .nil .nil)) (.node (some 298) (.node (some 474) (.node
  (some 795) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 190) (.node (some 262)
  (.node (some 392) (.node (some 752) .nil .nil) .nil) (.node (some 583) .nil .nil)) (.node (some
  329) (.node (some 511) .nil .nil) (.node (some 669) .nil .nil))))) (.node (some 52) (.node (some
  99) (.node (some 135) (.node (some 204) (.node (some 357) (.node (some 692) .nil .nil) .nil)
  (.node (some 545) .nil .nil)) (.node (some 286) (.node (some 442) (.node (some 787) .nil .nil)
  .nil) (.node (some 634) .nil .nil))) (.node (some 167) (.node (some 247) (.node (some 378)
  (.node (some 745) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node (some 317) (.node (some
  508) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 116) (.node (some 155) (.node (some
  227) (.node (some 372) (.node (some 735) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node
  (some 300) (.node (some 478) (.node (some 798) .nil .nil) .nil) (.node (some 651) .nil .nil)))
  (.node (some 195) (.node (some 265) (.node (some 409) (.node (some 760) .nil .nil) .nil) (.node
  (some 615) .nil .nil)) (.node (some 335) (.node (some 517) .nil .nil) (.node (some 687) .nil
  .nil))))))) (.node (some 25) (.node (some 39) (.node (some 43) (.node (some 76) (.node (some
  116) (.node (some 199) (.node (some 335) (.node (some 689) .nil .nil) .nil) (.node (some 523)
  .nil .nil)) (.node (some 272) (.node (some 409) (.node (some 782) .nil .nil) .nil) (.node (some
  622) .nil .nil))) (.node (some 160) (.node (some 237) (.node (some 375) (.node (some 740) .nil
  .nil) .nil) (.node (some 560) .nil .nil)) (.node (some 304) (.node (some 484) (.node (some 803)
  .nil .nil) .nil) (.node (some 655) .nil .nil)))) (.node (some 110) (.node (some 144) (.node
  (some 215) (.node (some 363) (.node (some 714) .nil .nil) .nil) (.node (some 545) .nil .nil))
  (.node (some 291) (.node (some 466) (.node (some 787) .nil .nil) .nil) (.node (some 640) .nil
  .nil))) (.node (some 182) (.node (some 254) (.node (some 396) (.node (some 751) .nil .nil) .nil)
  (.node (some 575) .nil .nil)) (.node (some 327) (.node (some 508) .nil .nil) (.node (some 669)
  .nil .nil))))) (.node (some 52) (.node (some 97) (.node (some 134) (.node (some 204) (.node
  (some 361) (.node (some 692) .nil .nil) .nil) (.node (some 537) .nil .nil)) (.node (some 290)
  (.node (some 434) (.node (some 786) .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some
  167) (.node (some 247) (.node (some 378) (.node (some 749) .nil .nil) .nil) (.node (some 571)
  .nil .nil)) (.node (some 321) (.node (some 501) .nil .nil) (.node (some 663) .nil .nil))))
  (.node (some 111) (.node (some 147) (.node (some 219) (.node (some 366) (.node (some 733) .nil
  .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some 478) (.node (some 798)
  .nil .nil) .nil) (.node (some 643) .nil .nil))) (.node (some 195) (.node (some 265) (.node (some
  401) (.node (some 752) .nil .nil) .nil) (.node (some 607) .nil .nil)) (.node (some 329) (.node
  (some 517) .nil .nil) (.node (some 679) .nil .nil)))))) (.node (some 39) (.node (some 52) (.node
  (some 92) (.node (some 128) (.node (some 201) (.node (some 345) (.node (some 692) .nil .nil)
  .nil) (.node (some 523) .nil .nil)) (.node (some 273) (.node (some 418) (.node (some 782) .nil
  .nil) .nil) (.node (some 626) .nil .nil))) (.node (some 165) (.node (some 241) (.node (some 378)
  (.node (some 740) .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node (some 309) (.node (some
  485) .nil .nil) (.node (some 661) .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some
  215) (.node (some 366) (.node (some 730) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node
  (some 298) (.node (some 478) (.node (some 793) .nil .nil) .nil) (.node (some 640) .nil .nil)))
  (.node (some 195) (.node (some 260) (.node (some 396) (.node (some 752) .nil .nil) .nil) (.node
  (some 591) .nil .nil)) (.node (some 329) (.node (some 517) .nil .nil) (.node (some 669) .nil
  .nil))))) (.node (some 60) (.node (some 101) (.node (some 138) (.node (some 204) (.node (some
  359) (.node (some 698) .nil .nil) .nil) (.node (some 541) .nil .nil)) (.node (some 288) (.node
  (some 450) (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 167)
  (.node (some 247) (.node (some 383) (.node (some 747) .nil .nil) .nil) (.node (some 571) .nil
  .nil)) (.node (some 321) (.node (some 504) .nil .nil) (.node (some 663) .nil .nil)))) (.node
  (some 116) (.node (some 162) (.node (some 235) (.node (some 370) (.node (some 737) .nil .nil)
  .nil) (.node (some 556) .nil .nil)) (.node (some 304) (.node (some 484) (.node (some 803) .nil
  .nil) .nil) (.node (some 655) .nil .nil))) (.node (some 199) (.node (some 272) (.node (some 409)
  (.node (some 768) .nil .nil) .nil) (.node (some 623) .nil .nil)) (.node (some 335) (.node (some
  520) .nil .nil) (.node (some 685) .nil .nil)))))))) (.node (some 13) (.node (some 21) (.node
  (some 37) (.node (some 39) (.node (some 72) (.node (some 116) (.node (some 199) (.node (some
  335) (.node (some 689) .nil .nil) .nil) (.node (some 523) .nil .nil)) (.node (some 272) (.node
  (some 409) (.node (some 780) .nil .nil) .nil) (.node (some 622) .nil .nil))) (.node (some 158)
  (.node (some 237) (.node (some 373) (.node (some 740) .nil .nil) .nil) (.node (some 564) .nil
  .nil)) (.node (some 304) (.node (some 484) (.node (some 803) .nil .nil) .nil) (.node (some 653)
  .nil .nil)))) (.node (some 106) (.node (some 142) (.node (some 214) (.node (some 361) (.node
  (some 710) .nil .nil) .nil) (.node (some 545) .nil .nil)) (.node (some 290) (.node (some 462)
  (.node (some 787) .nil .nil) .nil) (.node (some 638) .nil .nil))) (.node (some 178) (.node (some
  250) (.node (some 396) (.node (some 749) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node
  (some 323) (.node (some 508) .nil .nil) (.node (some 669) .nil .nil))))) (.node (some 52) (.node
  (some 101) (.node (some 138) (.node (some 204) (.node (some 357) (.node (some 692) .nil .nil)
  .nil) (.node (some 533) .nil .nil)) (.node (some 285) (.node (some 430) (.node (some 782) .nil
  .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 167) (.node (some 247) (.node (some 378)
  (.node (some 745) .nil .nil) .nil) (.node (some 570) .nil .nil)) (.node (some 321) (.node (some
  497) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some
  215) (.node (some 366) (.node (some 732) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node
  (some 298) (.node (some 476) (.node (some 796) .nil .nil) .nil) (.node (some 640) .nil .nil)))
  (.node (some 193) (.node (some 263) (.node (some 397) (.node (some 752) .nil .nil) .nil) (.node
  (some 603) .nil .nil)) (.node (some 329) (.node (some 517) .nil .nil) (.node (some 675) .nil
  .nil)))))) (.node (some 36) (.node (some 52) (.node (some 88) (.node (some 124) (.node (some
  199) (.node (some 341) (.node (some 692) .nil .nil) .nil) (.node (some 523) .nil .nil)) (.node
  (some 272) (.node (some 414) (.node (some 779) .nil .nil) .nil) (.node (some 626) .nil .nil)))
  (.node (some 162) (.node (some 241) (.node (some 378) (.node (some 740) .nil .nil) .nil) (.node
  (some 564) .nil .nil)) (.node (some 305) (.node (some 484) (.node (some 803) .nil .nil) .nil)
  (.node (some 657) .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some 215) (.node
  (some 366) (.node (some 726) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298)
  (.node (some 478) (.node (some 798) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some
  195) (.node (some 265) (.node (some 394) (.node (some 752) .nil .nil) .nil) (.node (some 587)
  .nil .nil)) (.node (some 329) (.node (some 515) .nil .nil) (.node (some 669) .nil .nil)))))
  (.node (some 56) (.node (some 101) (.node (some 138) (.node (some 204) (.node (some 357) (.node
  (some 694) .nil .nil) .nil) (.node (some 545) .nil .nil)) (.node (some 286) (.node (some 446)
  (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 167) (.node (some
  247) (.node (some 379) (.node (some 745) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node
  (some 319) (.node (some 503) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 116) (.node
  (some 159) (.node (some 231) (.node (some 375) (.node (some 737) .nil .nil) .nil) (.node (some
  552) .nil .nil)) (.node (some 304) (.node (some 480) (.node (some 801) .nil .nil) .nil) (.node
  (some 655) .nil .nil))) (.node (some 196) (.node (some 268) (.node (some 409) (.node (some 764)
  .nil .nil) .nil) (.node (some 619) .nil .nil)) (.node (some 335) (.node (some 517) .nil .nil)
  (.node (some 689) .nil .nil))))))) (.node (some 29) (.node (some 35) (.node (some 47) (.node
  (some 80) (.node (some 116) (.node (some 199) (.node (some 335) (.node (some 689) .nil .nil)
  .nil) (.node (some 523) .nil .nil)) (.node (some 272) (.node (some 409) (.node (some 778) .nil
  .nil) .nil) (.node (some 624) .nil .nil))) (.node (some 162) (.node (some 238) (.node (some 375)
  (.node (some 740) .nil .nil) .nil) (.node (some 560) .nil .nil)) (.node (some 304) (.node (some
  484) (.node (some 803) .nil .nil) .nil) (.node (some 655) .nil .nil)))) (.node (some 110) (.node
  (some 144) (.node (some 215) (.node (some 366) (.node (some 718) .nil .nil) .nil) (.node (some
  545) .nil .nil)) (.node (some 295) (.node (some 470) (.node (some 791) .nil .nil) .nil) (.node
  (some 640) .nil .nil))) (.node (some 186) (.node (some 258) (.node (some 392) (.node (some 752)
  .nil .nil) .nil) (.node (some 579) .nil .nil)) (.node (some 329) (.node (some 508) .nil .nil)
  (.node (some 669) .nil .nil))))) (.node (some 52) (.node (some 97) (.node (some 134) (.node
  (some 204) (.node (some 361) (.node (some 692) .nil .nil) .nil) (.node (some 541) .nil .nil))
  (.node (some 290) (.node (some 438) (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil
  .nil))) (.node (some 167) (.node (some 247) (.node (some 378) (.node (some 749) .nil .nil) .nil)
  (.node (some 571) .nil .nil)) (.node (some 317) (.node (some 505) .nil .nil) (.node (some 663)
  .nil .nil)))) (.node (some 115) (.node (some 151) (.node (some 223) (.node (some 368) (.node
  (some 733) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some 478)
  (.node (some 798) .nil .nil) .nil) (.node (some 647) .nil .nil))) (.node (some 195) (.node (some
  265) (.node (some 405) (.node (some 756) .nil .nil) .nil) (.node (some 611) .nil .nil)) (.node
  (some 332) (.node (some 517) .nil .nil) (.node (some 683) .nil .nil)))))) (.node (some 39)
  (.node (some 52) (.node (some 96) (.node (some 132) (.node (some 204) (.node (some 349) (.node
  (some 692) .nil .nil) .nil) (.node (some 525) .nil .nil)) (.node (some 277) (.node (some 422)
  (.node (some 782) .nil .nil) .nil) (.node (some 629) .nil .nil))) (.node (some 167) (.node (some
  241) (.node (some 378) (.node (some 740) .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node
  (some 313) (.node (some 489) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 110) (.node
  (some 144) (.node (some 215) (.node (some 366) (.node (some 734) .nil .nil) .nil) (.node (some
  551) .nil .nil)) (.node (some 298) (.node (some 474) (.node (some 794) .nil .nil) .nil) (.node
  (some 640) .nil .nil))) (.node (some 191) (.node (some 261) (.node (some 396) (.node (some 752)
  .nil .nil) .nil) (.node (some 595) .nil .nil)) (.node (some 329) (.node (some 517) .nil .nil)
  (.node (some 669) .nil .nil))))) (.node (some 64) (.node (some 101) (.node (some 138) (.node
  (some 206) (.node (some 361) (.node (some 702) .nil .nil) .nil) (.node (some 541) .nil .nil))
  (.node (some 290) (.node (some 454) (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil
  .nil))) (.node (some 170) (.node (some 247) (.node (some 387) (.node (some 749) .nil .nil) .nil)
  (.node (some 571) .nil .nil)) (.node (some 321) (.node (some 504) .nil .nil) (.node (some 666)
  .nil .nil)))) (.node (some 116) (.node (some 157) (.node (some 239) (.node (some 371) (.node
  (some 737) .nil .nil) .nil) (.node (some 560) .nil .nil)) (.node (some 304) (.node (some 484)
  (.node (some 803) .nil .nil) .nil) (.node (some 651) .nil .nil))) (.node (some 199) (.node (some
  272) (.node (some 409) (.node (some 772) .nil .nil) .nil) (.node (some 626) .nil .nil)) (.node
  (some 335) (.node (some 523) .nil .nil) (.node (some 685) .nil .nil)))))))))) (.node (some 2)
  (.node (some 4) (.node (some 8) (.node (some 16) (.node (some 32) (.node (some 39) (.node (some
  67) (.node (some 116) (.node (some 199) (.node (some 335) (.node (some 685) .nil .nil) .nil)
  (.node (some 523) .nil .nil)) (.node (some 272) (.node (some 409) (.node (some 775) .nil .nil)
  .nil) (.node (some 626) .nil .nil))) (.node (some 158) (.node (some 241) (.node (some 371)
  (.node (some 739) .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node (some 304) (.node (some
  484) (.node (some 803) .nil .nil) .nil) (.node (some 651) .nil .nil)))) (.node (some 101) (.node
  (some 138) (.node (some 209) (.node (some 361) (.node (some 705) .nil .nil) .nil) (.node (some
  543) .nil .nil)) (.node (some 290) (.node (some 457) (.node (some 787) .nil .nil) .nil) (.node
  (some 634) .nil .nil))) (.node (some 173) (.node (some 247) (.node (some 390) (.node (some 749)
  .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node (some 321) (.node (some 506) .nil .nil)
  (.node (some 669) .nil .nil))))) (.node (some 52) (.node (some 99) (.node (some 135) (.node
  (some 204) (.node (some 352) (.node (some 692) .nil .nil) .nil) (.node (some 528) .nil .nil))
  (.node (some 280) (.node (some 425) (.node (some 782) .nil .nil) .nil) (.node (some 632) .nil
  .nil))) (.node (some 167) (.node (some 244) (.node (some 378) (.node (some 740) .nil .nil) .nil)
  (.node (some 565) .nil .nil)) (.node (some 316) (.node (some 492) .nil .nil) (.node (some 663)
  .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some 215) (.node (some 366) (.node
  (some 737) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some 474)
  (.node (some 794) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 191) (.node (some
  261) (.node (some 396) (.node (some 752) .nil .nil) .nil) (.node (some 598) .nil .nil)) (.node
  (some 329) (.node (some 517) .nil .nil) (.node (some 670) .nil .nil)))))) (.node (some 35)
  (.node (some 50) (.node (some 83) (.node (some 119) (.node (some 199) (.node (some 336) (.node
  (some 689) .nil .nil) .nil) (.node (some 523) .nil .nil)) (.node (some 272) (.node (some 409)
  (.node (some 778) .nil .nil) .nil) (.node (some 626) .nil .nil))) (.node (some 162) (.node (some
  239) (.node (some 375) (.node (some 740) .nil .nil) .nil) (.node (some 562) .nil .nil)) (.node
  (some 304) (.node (some 484) (.node (some 803) .nil .nil) .nil) (.node (some 655) .nil .nil))))
  (.node (some 110) (.node (some 144) (.node (some 215) (.node (some 366) (.node (some 721) .nil
  .nil) .nil) (.node (some 546) .nil .nil)) (.node (some 298) (.node (some 473) (.node (some 794)
  .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 189) (.node (some 261) (.node (some
  392) (.node (some 752) .nil .nil) .nil) (.node (some 582) .nil .nil)) (.node (some 329) (.node
  (some 510) .nil .nil) (.node (some 669) .nil .nil))))) (.node (some 52) (.node (some 98) (.node
  (some 134) (.node (some 204) (.node (some 357) (.node (some 692) .nil .nil) .nil) (.node (some
  545) .nil .nil)) (.node (some 286) (.node (some 441) (.node (some 787) .nil .nil) .nil) (.node
  (some 634) .nil .nil))) (.node (some 167) (.node (some 247) (.node (some 378) (.node (some 745)
  .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node (some 317) (.node (some 508) .nil .nil)
  (.node (some 663) .nil .nil)))) (.node (some 116) (.node (some 154) (.node (some 226) (.node
  (some 371) (.node (some 735) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 299)
  (.node (some 478) (.node (some 798) .nil .nil) .nil) (.node (some 650) .nil .nil))) (.node (some
  195) (.node (some 265) (.node (some 408) (.node (some 759) .nil .nil) .nil) (.node (some 614)
  .nil .nil)) (.node (some 335) (.node (some 517) .nil .nil) (.node (some 686) .nil .nil)))))))
  (.node (some 24) (.node (some 39) (.node (some 42) (.node (some 75) (.node (some 116) (.node
  (some 199) (.node (some 335) (.node (some 689) .nil .nil) .nil) (.node (some 523) .nil .nil))
  (.node (some 272) (.node (some 409) (.node (some 782) .nil .nil) .nil) (.node (some 622) .nil
  .nil))) (.node (some 160) (.node (some 237) (.node (some 375) (.node (some 740) .nil .nil) .nil)
  (.node (some 560) .nil .nil)) (.node (some 304) (.node (some 484) (.node (some 803) .nil .nil)
  .nil) (.node (some 655) .nil .nil)))) (.node (some 109) (.node (some 144) (.node (some 215)
  (.node (some 362) (.node (some 713) .nil .nil) .nil) (.node (some 545) .nil .nil)) (.node (some
  290) (.node (some 465) (.node (some 787) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node
  (some 181) (.node (some 253) (.node (some 396) (.node (some 750) .nil .nil) .nil) (.node (some
  574) .nil .nil)) (.node (some 326) (.node (some 508) .nil .nil) (.node (some 669) .nil .nil)))))
  (.node (some 52) (.node (some 97) (.node (some 133) (.node (some 204) (.node (some 361) (.node
  (some 692) .nil .nil) .nil) (.node (some 536) .nil .nil)) (.node (some 288) (.node (some 433)
  (.node (some 785) .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 167) (.node (some
  247) (.node (some 378) (.node (some 749) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node
  (some 321) (.node (some 500) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 110) (.node
  (some 146) (.node (some 218) (.node (some 366) (.node (some 733) .nil .nil) .nil) (.node (some
  551) .nil .nil)) (.node (some 298) (.node (some 478) (.node (some 798) .nil .nil) .nil) (.node
  (some 642) .nil .nil))) (.node (some 195) (.node (some 265) (.node (some 400) (.node (some 752)
  .nil .nil) .nil) (.node (some 606) .nil .nil)) (.node (some 329) (.node (some 517) .nil .nil)
  (.node (some 678) .nil .nil)))))) (.node (some 37) (.node (some 52) (.node (some 91) (.node
  (some 127) (.node (some 200) (.node (some 344) (.node (some 692) .nil .nil) .nil) (.node (some
  523) .nil .nil)) (.node (some 272) (.node (some 417) (.node (some 780) .nil .nil) .nil) (.node
  (some 626) .nil .nil))) (.node (some 164) (.node (some 241) (.node (some 378) (.node (some 740)
  .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node (some 308) (.node (some 484) (.node (some
  805) .nil .nil) .nil) (.node (some 660) .nil .nil)))) (.node (some 110) (.node (some 144) (.node
  (some 215) (.node (some 366) (.node (some 729) .nil .nil) .nil) (.node (some 551) .nil .nil))
  (.node (some 298) (.node (some 478) (.node (some 798) .nil .nil) .nil) (.node (some 640) .nil
  .nil))) (.node (some 195) (.node (some 265) (.node (some 396) (.node (some 752) .nil .nil) .nil)
  (.node (some 590) .nil .nil)) (.node (some 329) (.node (some 517) .nil .nil) (.node (some 669)
  .nil .nil))))) (.node (some 59) (.node (some 101) (.node (some 138) (.node (some 204) (.node
  (some 359) (.node (some 697) .nil .nil) .nil) (.node (some 541) .nil .nil)) (.node (some 287)
  (.node (some 449) (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some
  167) (.node (some 247) (.node (some 382) (.node (some 747) .nil .nil) .nil) (.node (some 571)
  .nil .nil)) (.node (some 321) (.node (some 504) .nil .nil) (.node (some 663) .nil .nil))))
  (.node (some 116) (.node (some 162) (.node (some 234) (.node (some 375) (.node (some 737) .nil
  .nil) .nil) (.node (some 555) .nil .nil)) (.node (some 304) (.node (some 483) (.node (some 803)
  .nil .nil) .nil) (.node (some 655) .nil .nil))) (.node (some 199) (.node (some 271) (.node (some
  409) (.node (some 767) .nil .nil) .nil) (.node (some 622) .nil .nil)) (.node (some 335) (.node
  (some 519) .nil .nil) (.node (some 684) .nil .nil)))))))) (.node (some 12) (.node (some 20)
  (.node (some 36) (.node (some 39) (.node (some 71) (.node (some 116) (.node (some 199) (.node
  (some 335) (.node (some 687) .nil .nil) .nil) (.node (some 523) .nil .nil)) (.node (some 272)
  (.node (some 409) (.node (some 779) .nil .nil) .nil) (.node (some 622) .nil .nil))) (.node (some
  158) (.node (some 236) (.node (some 373) (.node (some 740) .nil .nil) .nil) (.node (some 564)
  .nil .nil)) (.node (some 304) (.node (some 484) (.node (some 803) .nil .nil) .nil) (.node (some
  653) .nil .nil)))) (.node (some 105) (.node (some 141) (.node (some 213) (.node (some 361)
  (.node (some 709) .nil .nil) .nil) (.node (some 545) .nil .nil)) (.node (some 290) (.node (some
  461) (.node (some 787) .nil .nil) .nil) (.node (some 637) .nil .nil))) (.node (some 177) (.node
  (some 249) (.node (some 394) (.node (some 749) .nil .nil) .nil) (.node (some 571) .nil .nil))
  (.node (some 322) (.node (some 508) .nil .nil) (.node (some 669) .nil .nil))))) (.node (some 52)
  (.node (some 101) (.node (some 138) (.node (some 204) (.node (some 356) (.node (some 692) .nil
  .nil) .nil) (.node (some 532) .nil .nil)) (.node (some 284) (.node (some 429) (.node (some 782)
  .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 167) (.node (some 247) (.node (some
  378) (.node (some 744) .nil .nil) .nil) (.node (some 569) .nil .nil)) (.node (some 321) (.node
  (some 496) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 110) (.node (some 144) (.node
  (some 215) (.node (some 366) (.node (some 737) .nil .nil) .nil) (.node (some 551) .nil .nil))
  (.node (some 298) (.node (some 476) (.node (some 796) .nil .nil) .nil) (.node (some 640) .nil
  .nil))) (.node (some 192) (.node (some 263) (.node (some 396) (.node (some 752) .nil .nil) .nil)
  (.node (some 602) .nil .nil)) (.node (some 329) (.node (some 517) .nil .nil) (.node (some 674)
  .nil .nil)))))) (.node (some 35) (.node (some 52) (.node (some 87) (.node (some 123) (.node
  (some 199) (.node (some 340) (.node (some 692) .nil .nil) .nil) (.node (some 523) .nil .nil))
  (.node (some 272) (.node (some 413) (.node (some 778) .nil .nil) .nil) (.node (some 626) .nil
  .nil))) (.node (some 162) (.node (some 241) (.node (some 377) (.node (some 740) .nil .nil) .nil)
  (.node (some 564) .nil .nil)) (.node (some 304) (.node (some 484) (.node (some 803) .nil .nil)
  .nil) (.node (some 656) .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some 215)
  (.node (some 366) (.node (some 725) .nil .nil) .nil) (.node (some 550) .nil .nil)) (.node (some
  298) (.node (some 478) (.node (some 798) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node
  (some 193) (.node (some 265) (.node (some 393) (.node (some 752) .nil .nil) .nil) (.node (some
  586) .nil .nil)) (.node (some 329) (.node (some 514) .nil .nil) (.node (some 669) .nil .nil)))))
  (.node (some 55) (.node (some 101) (.node (some 136) (.node (some 204) (.node (some 357) (.node
  (some 693) .nil .nil) .nil) (.node (some 545) .nil .nil)) (.node (some 286) (.node (some 445)
  (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 167) (.node (some
  247) (.node (some 378) (.node (some 745) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node
  (some 319) (.node (some 508) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 116) (.node
  (some 158) (.node (some 230) (.node (some 375) (.node (some 737) .nil .nil) .nil) (.node (some
  551) .nil .nil)) (.node (some 303) (.node (some 479) (.node (some 800) .nil .nil) .nil) (.node
  (some 655) .nil .nil))) (.node (some 195) (.node (some 267) (.node (some 409) (.node (some 763)
  .nil .nil) .nil) (.node (some 618) .nil .nil)) (.node (some 335) (.node (some 517) .nil .nil)
  (.node (some 689) .nil .nil))))))) (.node (some 28) (.node (some 34) (.node (some 46) (.node
  (some 79) (.node (some 116) (.node (some 199) (.node (some 335) (.node (some 689) .nil .nil)
  .nil) (.node (some 523) .nil .nil)) (.node (some 272) (.node (some 409) (.node (some 777) .nil
  .nil) .nil) (.node (some 624) .nil .nil))) (.node (some 162) (.node (some 237) (.node (some 375)
  (.node (some 740) .nil .nil) .nil) (.node (some 560) .nil .nil)) (.node (some 304) (.node (some
  484) (.node (some 803) .nil .nil) .nil) (.node (some 655) .nil .nil)))) (.node (some 110) (.node
  (some 144) (.node (some 215) (.node (some 366) (.node (some 717) .nil .nil) .nil) (.node (some
  545) .nil .nil)) (.node (some 294) (.node (some 469) (.node (some 790) .nil .nil) .nil) (.node
  (some 640) .nil .nil))) (.node (some 185) (.node (some 257) (.node (some 392) (.node (some 752)
  .nil .nil) .nil) (.node (some 578) .nil .nil)) (.node (some 329) (.node (some 508) .nil .nil)
  (.node (some 669) .nil .nil))))) (.node (some 52) (.node (some 97) (.node (some 134) (.node
  (some 204) (.node (some 361) (.node (some 692) .nil .nil) .nil) (.node (some 540) .nil .nil))
  (.node (some 290) (.node (some 437) (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil
  .nil))) (.node (some 167) (.node (some 247) (.node (some 378) (.node (some 749) .nil .nil) .nil)
  (.node (some 571) .nil .nil)) (.node (some 317) (.node (some 504) .nil .nil) (.node (some 663)
  .nil .nil)))) (.node (some 114) (.node (some 150) (.node (some 222) (.node (some 367) (.node
  (some 733) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some 478)
  (.node (some 798) .nil .nil) .nil) (.node (some 646) .nil .nil))) (.node (some 195) (.node (some
  265) (.node (some 404) (.node (some 755) .nil .nil) .nil) (.node (some 610) .nil .nil)) (.node
  (some 331) (.node (some 517) .nil .nil) (.node (some 682) .nil .nil)))))) (.node (some 39)
  (.node (some 52) (.node (some 95) (.node (some 131) (.node (some 204) (.node (some 348) (.node
  (some 692) .nil .nil) .nil) (.node (some 524) .nil .nil)) (.node (some 276) (.node (some 421)
  (.node (some 782) .nil .nil) .nil) (.node (some 628) .nil .nil))) (.node (some 167) (.node (some
  241) (.node (some 378) (.node (some 740) .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node
  (some 312) (.node (some 488) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 110) (.node
  (some 144) (.node (some 215) (.node (some 366) (.node (some 733) .nil .nil) .nil) (.node (some
  551) .nil .nil)) (.node (some 298) (.node (some 474) (.node (some 794) .nil .nil) .nil) (.node
  (some 640) .nil .nil))) (.node (some 191) (.node (some 261) (.node (some 396) (.node (some 752)
  .nil .nil) .nil) (.node (some 594) .nil .nil)) (.node (some 329) (.node (some 517) .nil .nil)
  (.node (some 669) .nil .nil))))) (.node (some 63) (.node (some 101) (.node (some 138) (.node
  (some 205) (.node (some 361) (.node (some 701) .nil .nil) .nil) (.node (some 541) .nil .nil))
  (.node (some 290) (.node (some 453) (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil
  .nil))) (.node (some 169) (.node (some 247) (.node (some 386) (.node (some 749) .nil .nil) .nil)
  (.node (some 571) .nil .nil)) (.node (some 321) (.node (some 504) .nil .nil) (.node (some 665)
  .nil .nil)))) (.node (some 116) (.node (some 162) (.node (some 238) (.node (some 371) (.node
  (some 737) .nil .nil) .nil) (.node (some 559) .nil .nil)) (.node (some 304) (.node (some 484)
  (.node (some 803) .nil .nil) .nil) (.node (some 651) .nil .nil))) (.node (some 199) (.node (some
  272) (.node (some 409) (.node (some 771) .nil .nil) .nil) (.node (some 626) .nil .nil)) (.node
  (some 335) (.node (some 523) .nil .nil) (.node (some 685) .nil .nil))))))))) (.node (some 6)
  (.node (some 10) (.node (some 18) (.node (some 34) (.node (some 39) (.node (some 69) (.node
  (some 116) (.node (some 199) (.node (some 335) (.node (some 687) .nil .nil) .nil) (.node (some
  523) .nil .nil)) (.node (some 272) (.node (some 409) (.node (some 777) .nil .nil) .nil) (.node
  (some 622) .nil .nil))) (.node (some 158) (.node (some 241) (.node (some 372) (.node (some 740)
  .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node (some 304) (.node (some 484) (.node (some
  803) .nil .nil) .nil) (.node (some 651) .nil .nil)))) (.node (some 103) (.node (some 139) (.node
  (some 211) (.node (some 361) (.node (some 707) .nil .nil) .nil) (.node (some 543) .nil .nil))
  (.node (some 290) (.node (some 459) (.node (some 787) .nil .nil) .nil) (.node (some 635) .nil
  .nil))) (.node (some 175) (.node (some 247) (.node (some 392) (.node (some 749) .nil .nil) .nil)
  (.node (some 571) .nil .nil)) (.node (some 321) (.node (some 508) .nil .nil) (.node (some 669)
  .nil .nil))))) (.node (some 52) (.node (some 101) (.node (some 138) (.node (some 204) (.node
  (some 354) (.node (some 692) .nil .nil) .nil) (.node (some 530) .nil .nil)) (.node (some 282)
  (.node (some 427) (.node (some 782) .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some
  167) (.node (some 246) (.node (some 378) (.node (some 742) .nil .nil) .nil) (.node (some 567)
  .nil .nil)) (.node (some 318) (.node (some 494) .nil .nil) (.node (some 663) .nil .nil))))
  (.node (some 110) (.node (some 144) (.node (some 215) (.node (some 366) (.node (some 737) .nil
  .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some 474) (.node (some 795)
  .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 191) (.node (some 262) (.node (some
  396) (.node (some 752) .nil .nil) .nil) (.node (some 600) .nil .nil)) (.node (some 329) (.node
  (some 517) .nil .nil) (.node (some 672) .nil .nil)))))) (.node (some 35) (.node (some 52) (.node
  (some 85) (.node (some 121) (.node (some 199) (.node (some 338) (.node (some 690) .nil .nil)
  .nil) (.node (some 523) .nil .nil)) (.node (some 272) (.node (some 411) (.node (some 778) .nil
  .nil) .nil) (.node (some 626) .nil .nil))) (.node (some 162) (.node (some 241) (.node (some 375)
  (.node (some 740) .nil .nil) .nil) (.node (some 562) .nil .nil)) (.node (some 304) (.node (some
  484) (.node (some 803) .nil .nil) .nil) (.node (some 655) .nil .nil)))) (.node (some 110) (.node
  (some 144) (.node (some 215) (.node (some 366) (.node (some 723) .nil .nil) .nil) (.node (some
  548) .nil .nil)) (.node (some 298) (.node (some 475) (.node (some 796) .nil .nil) .nil) (.node
  (some 640) .nil .nil))) (.node (some 191) (.node (some 263) (.node (some 392) (.node (some 752)
  .nil .nil) .nil) (.node (some 584) .nil .nil)) (.node (some 329) (.node (some 512) .nil .nil)
  (.node (some 669) .nil .nil))))) (.node (some 53) (.node (some 99) (.node (some 136) (.node
  (some 204) (.node (some 357) (.node (some 692) .nil .nil) .nil) (.node (some 545) .nil .nil))
  (.node (some 286) (.node (some 443) (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil
  .nil))) (.node (some 167) (.node (some 247) (.node (some 378) (.node (some 745) .nil .nil) .nil)
  (.node (some 571) .nil .nil)) (.node (some 317) (.node (some 508) .nil .nil) (.node (some 663)
  .nil .nil)))) (.node (some 116) (.node (some 156) (.node (some 228) (.node (some 373) (.node
  (some 737) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 301) (.node (some 478)
  (.node (some 798) .nil .nil) .nil) (.node (some 652) .nil .nil))) (.node (some 195) (.node (some
  265) (.node (some 409) (.node (some 761) .nil .nil) .nil) (.node (some 616) .nil .nil)) (.node
  (some 335) (.node (some 517) .nil .nil) (.node (some 689) .nil .nil))))))) (.node (some 26)
  (.node (some 39) (.node (some 44) (.node (some 77) (.node (some 116) (.node (some 199) (.node
  (some 335) (.node (some 689) .nil .nil) .nil) (.node (some 523) .nil .nil)) (.node (some 272)
  (.node (some 409) (.node (some 782) .nil .nil) .nil) (.node (some 623) .nil .nil))) (.node (some
  162) (.node (some 237) (.node (some 375) (.node (some 740) .nil .nil) .nil) (.node (some 560)
  .nil .nil)) (.node (some 304) (.node (some 484) (.node (some 803) .nil .nil) .nil) (.node (some
  655) .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some 215) (.node (some 364)
  (.node (some 715) .nil .nil) .nil) (.node (some 545) .nil .nil)) (.node (some 292) (.node (some
  467) (.node (some 788) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 183) (.node
  (some 255) (.node (some 396) (.node (some 752) .nil .nil) .nil) (.node (some 576) .nil .nil))
  (.node (some 328) (.node (some 508) .nil .nil) (.node (some 669) .nil .nil))))) (.node (some 52)
  (.node (some 97) (.node (some 134) (.node (some 204) (.node (some 361) (.node (some 692) .nil
  .nil) .nil) (.node (some 538) .nil .nil)) (.node (some 290) (.node (some 435) (.node (some 787)
  .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 167) (.node (some 247) (.node (some
  378) (.node (some 749) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node (some 316) (.node
  (some 502) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 112) (.node (some 148) (.node
  (some 220) (.node (some 366) (.node (some 733) .nil .nil) .nil) (.node (some 551) .nil .nil))
  (.node (some 298) (.node (some 478) (.node (some 798) .nil .nil) .nil) (.node (some 644) .nil
  .nil))) (.node (some 195) (.node (some 265) (.node (some 402) (.node (some 753) .nil .nil) .nil)
  (.node (some 608) .nil .nil)) (.node (some 329) (.node (some 517) .nil .nil) (.node (some 680)
  .nil .nil)))))) (.node (some 39) (.node (some 52) (.node (some 93) (.node (some 129) (.node
  (some 202) (.node (some 346) (.node (some 692) .nil .nil) .nil) (.node (some 523) .nil .nil))
  (.node (some 274) (.node (some 419) (.node (some 782) .nil .nil) .nil) (.node (some 626) .nil
  .nil))) (.node (some 166) (.node (some 241) (.node (some 378) (.node (some 740) .nil .nil) .nil)
  (.node (some 564) .nil .nil)) (.node (some 310) (.node (some 486) .nil .nil) (.node (some 662)
  .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some 215) (.node (some 366) (.node
  (some 731) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some 473)
  (.node (some 794) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 195) (.node (some
  261) (.node (some 396) (.node (some 752) .nil .nil) .nil) (.node (some 592) .nil .nil)) (.node
  (some 329) (.node (some 517) .nil .nil) (.node (some 669) .nil .nil))))) (.node (some 61) (.node
  (some 101) (.node (some 138) (.node (some 204) (.node (some 359) (.node (some 699) .nil .nil)
  .nil) (.node (some 541) .nil .nil)) (.node (some 288) (.node (some 451) (.node (some 787) .nil
  .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 167) (.node (some 247) (.node (some 384)
  (.node (some 747) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node (some 321) (.node (some
  504) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 116) (.node (some 162) (.node (some
  236) (.node (some 371) (.node (some 737) .nil .nil) .nil) (.node (some 557) .nil .nil)) (.node
  (some 304) (.node (some 484) (.node (some 803) .nil .nil) .nil) (.node (some 650) .nil .nil)))
  (.node (some 199) (.node (some 272) (.node (some 409) (.node (some 769) .nil .nil) .nil) (.node
  (some 624) .nil .nil)) (.node (some 335) (.node (some 521) .nil .nil) (.node (some 685) .nil
  .nil)))))))) (.node (some 14) (.node (some 22) (.node (some 39) (.node (some 40) (.node (some
  73) (.node (some 116) (.node (some 199) (.node (some 335) (.node (some 689) .nil .nil) .nil)
  (.node (some 523) .nil .nil)) (.node (some 272) (.node (some 409) (.node (some 782) .nil .nil)
  .nil) (.node (some 622) .nil .nil))) (.node (some 159) (.node (some 237) (.node (some 375)
  (.node (some 740) .nil .nil) .nil) (.node (some 559) .nil .nil)) (.node (some 304) (.node (some
  484) (.node (some 803) .nil .nil) .nil) (.node (some 653) .nil .nil)))) (.node (some 107) (.node
  (some 143) (.node (some 215) (.node (some 361) (.node (some 711) .nil .nil) .nil) (.node (some
  545) .nil .nil)) (.node (some 290) (.node (some 463) (.node (some 787) .nil .nil) .nil) (.node
  (some 639) .nil .nil))) (.node (some 179) (.node (some 251) (.node (some 396) (.node (some 749)
  .nil .nil) .nil) (.node (some 572) .nil .nil)) (.node (some 324) (.node (some 508) .nil .nil)
  (.node (some 669) .nil .nil))))) (.node (some 52) (.node (some 101) (.node (some 138) (.node
  (some 204) (.node (some 358) (.node (some 692) .nil .nil) .nil) (.node (some 534) .nil .nil))
  (.node (some 286) (.node (some 431) (.node (some 783) .nil .nil) .nil) (.node (some 634) .nil
  .nil))) (.node (some 167) (.node (some 247) (.node (some 378) (.node (some 746) .nil .nil) .nil)
  (.node (some 571) .nil .nil)) (.node (some 321) (.node (some 498) .nil .nil) (.node (some 663)
  .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some 216) (.node (some 366) (.node
  (some 733) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some 476)
  (.node (some 798) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 193) (.node (some
  265) (.node (some 398) (.node (some 752) .nil .nil) .nil) (.node (some 604) .nil .nil)) (.node
  (some 329) (.node (some 517) .nil .nil) (.node (some 676) .nil .nil)))))) (.node (some 37)
  (.node (some 52) (.node (some 89) (.node (some 125) (.node (some 199) (.node (some 342) (.node
  (some 692) .nil .nil) .nil) (.node (some 523) .nil .nil)) (.node (some 272) (.node (some 415)
  (.node (some 780) .nil .nil) .nil) (.node (some 626) .nil .nil))) (.node (some 162) (.node (some
  241) (.node (some 378) (.node (some 740) .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node
  (some 306) (.node (some 484) (.node (some 803) .nil .nil) .nil) (.node (some 658) .nil .nil))))
  (.node (some 110) (.node (some 144) (.node (some 215) (.node (some 366) (.node (some 727) .nil
  .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298) (.node (some 478) (.node (some 798)
  .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some 195) (.node (some 265) (.node (some
  394) (.node (some 752) .nil .nil) .nil) (.node (some 588) .nil .nil)) (.node (some 329) (.node
  (some 516) .nil .nil) (.node (some 669) .nil .nil))))) (.node (some 57) (.node (some 101) (.node
  (some 138) (.node (some 204) (.node (some 357) (.node (some 695) .nil .nil) .nil) (.node (some
  540) .nil .nil)) (.node (some 286) (.node (some 447) (.node (some 787) .nil .nil) .nil) (.node
  (some 634) .nil .nil))) (.node (some 167) (.node (some 247) (.node (some 380) (.node (some 745)
  .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node (some 319) (.node (some 504) .nil .nil)
  (.node (some 663) .nil .nil)))) (.node (some 116) (.node (some 160) (.node (some 232) (.node
  (some 375) (.node (some 737) .nil .nil) .nil) (.node (some 553) .nil .nil)) (.node (some 304)
  (.node (some 481) (.node (some 802) .nil .nil) .nil) (.node (some 655) .nil .nil))) (.node (some
  197) (.node (some 269) (.node (some 409) (.node (some 765) .nil .nil) .nil) (.node (some 620)
  .nil .nil)) (.node (some 335) (.node (some 517) .nil .nil) (.node (some 689) .nil .nil)))))))
  (.node (some 30) (.node (some 35) (.node (some 48) (.node (some 81) (.node (some 117) (.node
  (some 199) (.node (some 335) (.node (some 689) .nil .nil) .nil) (.node (some 523) .nil .nil))
  (.node (some 272) (.node (some 409) (.node (some 778) .nil .nil) .nil) (.node (some 626) .nil
  .nil))) (.node (some 162) (.node (some 239) (.node (some 375) (.node (some 740) .nil .nil) .nil)
  (.node (some 560) .nil .nil)) (.node (some 304) (.node (some 484) (.node (some 803) .nil .nil)
  .nil) (.node (some 655) .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some 215)
  (.node (some 366) (.node (some 719) .nil .nil) .nil) (.node (some 545) .nil .nil)) (.node (some
  296) (.node (some 471) (.node (some 792) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node
  (some 187) (.node (some 259) (.node (some 392) (.node (some 752) .nil .nil) .nil) (.node (some
  580) .nil .nil)) (.node (some 329) (.node (some 508) .nil .nil) (.node (some 669) .nil .nil)))))
  (.node (some 52) (.node (some 97) (.node (some 134) (.node (some 204) (.node (some 356) (.node
  (some 692) .nil .nil) .nil) (.node (some 542) .nil .nil)) (.node (some 290) (.node (some 439)
  (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 167) (.node (some
  247) (.node (some 378) (.node (some 744) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node
  (some 317) (.node (some 506) .nil .nil) (.node (some 663) .nil .nil)))) (.node (some 116) (.node
  (some 152) (.node (some 224) (.node (some 369) (.node (some 734) .nil .nil) .nil) (.node (some
  551) .nil .nil)) (.node (some 298) (.node (some 478) (.node (some 798) .nil .nil) .nil) (.node
  (some 648) .nil .nil))) (.node (some 195) (.node (some 265) (.node (some 406) (.node (some 757)
  .nil .nil) .nil) (.node (some 612) .nil .nil)) (.node (some 333) (.node (some 517) .nil .nil)
  (.node (some 684) .nil .nil)))))) (.node (some 39) (.node (some 52) (.node (some 97) (.node
  (some 133) (.node (some 204) (.node (some 350) (.node (some 692) .nil .nil) .nil) (.node (some
  526) .nil .nil)) (.node (some 278) (.node (some 423) (.node (some 782) .nil .nil) .nil) (.node
  (some 630) .nil .nil))) (.node (some 167) (.node (some 242) (.node (some 378) (.node (some 740)
  .nil .nil) .nil) (.node (some 564) .nil .nil)) (.node (some 314) (.node (some 490) .nil .nil)
  (.node (some 663) .nil .nil)))) (.node (some 110) (.node (some 144) (.node (some 215) (.node
  (some 366) (.node (some 735) .nil .nil) .nil) (.node (some 551) .nil .nil)) (.node (some 298)
  (.node (some 474) (.node (some 794) .nil .nil) .nil) (.node (some 640) .nil .nil))) (.node (some
  191) (.node (some 261) (.node (some 396) (.node (some 752) .nil .nil) .nil) (.node (some 596)
  .nil .nil)) (.node (some 329) (.node (some 517) .nil .nil) (.node (some 669) .nil .nil)))))
  (.node (some 65) (.node (some 101) (.node (some 138) (.node (some 207) (.node (some 361) (.node
  (some 703) .nil .nil) .nil) (.node (some 541) .nil .nil)) (.node (some 290) (.node (some 455)
  (.node (some 787) .nil .nil) .nil) (.node (some 634) .nil .nil))) (.node (some 171) (.node (some
  247) (.node (some 388) (.node (some 749) .nil .nil) .nil) (.node (some 571) .nil .nil)) (.node
  (some 321) (.node (some 505) .nil .nil) (.node (some 667) .nil .nil)))) (.node (some 116) (.node
  (some 158) (.node (some 241) (.node (some 371) (.node (some 737) .nil .nil) .nil) (.node (some
  561) .nil .nil)) (.node (some 304) (.node (some 484) (.node (some 803) .nil .nil) .nil) (.node
  (some 651) .nil .nil))) (.node (some 199) (.node (some 272) (.node (some 409) (.node (some 773)
  .nil .nil) .nil) (.node (some 626) .nil .nil)) (.node (some 335) (.node (some 523) .nil .nil)
  (.node (some 685) .nil .nil)))))))))))

set_option maxRecDepth 100000 in
theorem phiT_ok : phiT.holds 0 phiTable = true := by decide +kernel

theorem phiTable_length : phiTable.length = 2457 := by decide +kernel

/-- `rmap` with its pc map read from the trie: the same map
(`rmap_eq`), for the kernel's evaluation only. -/
def rmapF : RMap :=
  { keepW := rmap.keepW, keepL := rmap.keepL, φ := fun p => (phiT.idx 2457 p).getD 806 }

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
    .br .tt 2457,   -- 2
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
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 81,   -- 71
    .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 72
    .br (.ne (.var "f") (.sym "NULL" 0)) 77,   -- 73
    .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 74
    .store (Ref.at "slot" (.add (.mul (.var "nt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 75
    .jmp 77,   -- 76
    .load "e" (Ref.at "cloex" (.add (.mul (.var "src") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 77
    .store (Ref.at "cloex" (.add (.mul (.var "nt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "e"),   -- 78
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
    .choose "more" (.lit 2),   -- 94
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 95
    .br (.eq (.var "cnt") (.lit 0)) 98,   -- 96
    .jmp 108,   -- 97
    .choose "t" (.lit 9),   -- 98
    .load "m" (Ref.at "onts" (.var "t")),   -- 99
    .br (.ne (.var "m") (.var "l")) 104,   -- 100
    .choose "t" (.lit 9),   -- 101
    .load "m" (Ref.at "onts" (.var "t")),   -- 102
    .jmp 100,   -- 103
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 104
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 105
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 106
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 107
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
    .choose "minfd" (.lit 1025),   -- 151
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 152
    .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 270,   -- 153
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
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 237,   -- 194
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 195
    .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 196
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 235,   -- 197
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 198
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 199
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
    .choose "more" (.lit 2),   -- 213
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 214
    .br (.eq (.var "cnt") (.lit 0)) 217,   -- 215
    .jmp 227,   -- 216
    .choose "t" (.lit 9),   -- 217
    .load "m" (Ref.at "onts" (.var "t")),   -- 218
    .br (.ne (.var "m") (.var "l")) 223,   -- 219
    .choose "t" (.lit 9),   -- 220
    .load "m" (Ref.at "onts" (.var "t")),   -- 221
    .jmp 219,   -- 222
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 223
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 224
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 225
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 226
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
    .choose "more" (.lit 2),   -- 250
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 251
    .br (.eq (.var "cnt") (.lit 0)) 254,   -- 252
    .jmp 264,   -- 253
    .choose "t" (.lit 9),   -- 254
    .load "m" (Ref.at "onts" (.var "t")),   -- 255
    .br (.ne (.var "m") (.var "l")) 260,   -- 256
    .choose "t" (.lit 9),   -- 257
    .load "m" (Ref.at "onts" (.var "t")),   -- 258
    .jmp 256,   -- 259
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 260
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 261
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 262
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 263
    .br (.eq (.var "more") (.lit 0)) 267,   -- 264
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 265
    .jmp 267,   -- 266
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 267
    .prim "preempt_enable",   -- 268
    .jmp 271,   -- 269
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 270
    .br (.lt (.var "r") (.sym "FD_MAX" 1024)) 273,   -- 271
    .jmp 274,   -- 272
    .assign "pf" (.var "f"),   -- 273
    .jmp 275,   -- 274
    .jmp 276,   -- 275
    .jmp 1306,   -- 276
    .br (.eq (.var "op") (.lit 6)) 362,   -- 277
    .br (.ne (.var "tab") (.lit 0)) 361,   -- 278
    .assign "fdt" (.var "tab"),   -- 279
    .choose "fd" (.lit 1025),   -- 280
    .assign "f" (.sym "NULL" 0),   -- 281
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 359,   -- 282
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
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 322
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
    .choose "more" (.lit 2),   -- 339
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 340
    .br (.eq (.var "cnt") (.lit 0)) 343,   -- 341
    .jmp 353,   -- 342
    .choose "t" (.lit 9),   -- 343
    .load "m" (Ref.at "onts" (.var "t")),   -- 344
    .br (.ne (.var "m") (.var "l")) 349,   -- 345
    .choose "t" (.lit 9),   -- 346
    .load "m" (Ref.at "onts" (.var "t")),   -- 347
    .jmp 345,   -- 348
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 349
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 350
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 351
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 352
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
    .choose "fd" (.lit 1025),   -- 365
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 366
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 452,   -- 367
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
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 407
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 408
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 409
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
    .choose "more" (.lit 2),   -- 423
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 424
    .br (.eq (.var "cnt") (.lit 0)) 427,   -- 425
    .jmp 437,   -- 426
    .choose "t" (.lit 9),   -- 427
    .load "m" (Ref.at "onts" (.var "t")),   -- 428
    .br (.ne (.var "m") (.var "l")) 433,   -- 429
    .choose "t" (.lit 9),   -- 430
    .load "m" (Ref.at "onts" (.var "t")),   -- 431
    .jmp 429,   -- 432
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 433
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 434
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 435
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 436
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
    .choose "oldfd" (.lit 1025),   -- 457
    .choose "newfd" (.lit 1025),   -- 458
    .choose "cloexec" (.lit 2),   -- 459
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 460
    .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 623,   -- 461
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
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 501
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
    .choose "more" (.lit 2),   -- 516
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 517
    .br (.eq (.var "cnt") (.lit 0)) 520,   -- 518
    .jmp 530,   -- 519
    .choose "t" (.lit 9),   -- 520
    .load "m" (Ref.at "onts" (.var "t")),   -- 521
    .br (.ne (.var "m") (.var "l")) 526,   -- 522
    .choose "t" (.lit 9),   -- 523
    .load "m" (Ref.at "onts" (.var "t")),   -- 524
    .jmp 522,   -- 525
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 526
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 527
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 528
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 529
    .br (.eq (.var "more") (.lit 0)) 533,   -- 530
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 531
    .jmp 533,   -- 532
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 533
    .prim "preempt_enable",   -- 534
    .jmp 623,   -- 535
    .jmp 537,   -- 536
    .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 537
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
    .choose "more" (.lit 2),   -- 552
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 553
    .br (.eq (.var "cnt") (.lit 0)) 556,   -- 554
    .jmp 566,   -- 555
    .choose "t" (.lit 9),   -- 556
    .load "m" (Ref.at "onts" (.var "t")),   -- 557
    .br (.ne (.var "m") (.var "l")) 562,   -- 558
    .choose "t" (.lit 9),   -- 559
    .load "m" (Ref.at "onts" (.var "t")),   -- 560
    .jmp 558,   -- 561
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 562
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 563
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 564
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 565
    .br (.eq (.var "more") (.lit 0)) 569,   -- 566
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 567
    .jmp 569,   -- 568
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 569
    .prim "preempt_enable",   -- 570
    .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 571
    .jmp 623,   -- 572
    .jmp 574,   -- 573
    .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 574
    .br (.ne (.var "of") (.var "f")) 579,   -- 575
    .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 576
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 577
    .jmp 580,   -- 578
    .assign "of" (.sym "NULL" 0),   -- 579
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 580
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
    .choose "more" (.lit 2),   -- 594
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 595
    .br (.eq (.var "cnt") (.lit 0)) 598,   -- 596
    .jmp 608,   -- 597
    .choose "t" (.lit 9),   -- 598
    .load "m" (Ref.at "onts" (.var "t")),   -- 599
    .br (.ne (.var "m") (.var "l")) 604,   -- 600
    .choose "t" (.lit 9),   -- 601
    .load "m" (Ref.at "onts" (.var "t")),   -- 602
    .jmp 600,   -- 603
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 604
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 605
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 606
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 607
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
    .choose "fd" (.lit 1025),   -- 628
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 629
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 707,   -- 630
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
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 670
    .br (.ne (.var "f") (.sym "NULL" 0)) 674,   -- 671
    .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 672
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
    .choose "more" (.lit 2),   -- 687
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 688
    .br (.eq (.var "cnt") (.lit 0)) 691,   -- 689
    .jmp 701,   -- 690
    .choose "t" (.lit 9),   -- 691
    .load "m" (Ref.at "onts" (.var "t")),   -- 692
    .br (.ne (.var "m") (.var "l")) 697,   -- 693
    .choose "t" (.lit 9),   -- 694
    .load "m" (Ref.at "onts" (.var "t")),   -- 695
    .jmp 693,   -- 696
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 697
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 698
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 699
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 700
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
    .choose "fd" (.lit 1025),   -- 712
    .choose "on" (.lit 2),   -- 713
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 714
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 793,   -- 715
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
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 755
    .br (.ne (.var "f") (.sym "NULL" 0)) 760,   -- 756
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 757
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
    .choose "more" (.lit 2),   -- 773
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 774
    .br (.eq (.var "cnt") (.lit 0)) 777,   -- 775
    .jmp 787,   -- 776
    .choose "t" (.lit 9),   -- 777
    .load "m" (Ref.at "onts" (.var "t")),   -- 778
    .br (.ne (.var "m") (.var "l")) 783,   -- 779
    .choose "t" (.lit 9),   -- 780
    .load "m" (Ref.at "onts" (.var "t")),   -- 781
    .jmp 779,   -- 782
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 783
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 784
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 785
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 786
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
    .assign "rb" (.sym "FD_MAX" 1024),   -- 798
    .choose "minfd" (.lit 1025),   -- 799
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 800
    .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 917,   -- 801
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
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 884,   -- 842
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 843
    .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 844
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 882,   -- 845
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 846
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
    .choose "more" (.lit 2),   -- 860
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 861
    .br (.eq (.var "cnt") (.lit 0)) 864,   -- 862
    .jmp 874,   -- 863
    .choose "t" (.lit 9),   -- 864
    .load "m" (Ref.at "onts" (.var "t")),   -- 865
    .br (.ne (.var "m") (.var "l")) 870,   -- 866
    .choose "t" (.lit 9),   -- 867
    .load "m" (Ref.at "onts" (.var "t")),   -- 868
    .jmp 866,   -- 869
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 870
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 871
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 872
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 873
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
    .choose "more" (.lit 2),   -- 897
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 898
    .br (.eq (.var "cnt") (.lit 0)) 901,   -- 899
    .jmp 911,   -- 900
    .choose "t" (.lit 9),   -- 901
    .load "m" (Ref.at "onts" (.var "t")),   -- 902
    .br (.ne (.var "m") (.var "l")) 907,   -- 903
    .choose "t" (.lit 9),   -- 904
    .load "m" (Ref.at "onts" (.var "t")),   -- 905
    .jmp 903,   -- 906
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 907
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 908
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 909
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 910
    .br (.eq (.var "more") (.lit 0)) 914,   -- 911
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 912
    .jmp 914,   -- 913
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 914
    .prim "preempt_enable",   -- 915
    .jmp 918,   -- 916
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 917
    .assign "ra" (.var "r"),   -- 918
    .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 1208,   -- 919
    .choose "two" (.lit 2),   -- 920
    .br (.ne (.var "two") (.lit 0)) 1043,   -- 921
    .choose "minfd" (.lit 1025),   -- 922
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 923
    .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1040,   -- 924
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
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1007,   -- 965
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 966
    .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 967
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1005,   -- 968
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 969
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
    .choose "more" (.lit 2),   -- 983
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 984
    .br (.eq (.var "cnt") (.lit 0)) 987,   -- 985
    .jmp 997,   -- 986
    .choose "t" (.lit 9),   -- 987
    .load "m" (Ref.at "onts" (.var "t")),   -- 988
    .br (.ne (.var "m") (.var "l")) 993,   -- 989
    .choose "t" (.lit 9),   -- 990
    .load "m" (Ref.at "onts" (.var "t")),   -- 991
    .jmp 989,   -- 992
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 993
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 994
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 995
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 996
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
    .choose "more" (.lit 2),   -- 1020
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1021
    .br (.eq (.var "cnt") (.lit 0)) 1024,   -- 1022
    .jmp 1034,   -- 1023
    .choose "t" (.lit 9),   -- 1024
    .load "m" (Ref.at "onts" (.var "t")),   -- 1025
    .br (.ne (.var "m") (.var "l")) 1030,   -- 1026
    .choose "t" (.lit 9),   -- 1027
    .load "m" (Ref.at "onts" (.var "t")),   -- 1028
    .jmp 1026,   -- 1029
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1030
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1031
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1032
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1033
    .br (.eq (.var "more") (.lit 0)) 1037,   -- 1034
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1035
    .jmp 1037,   -- 1036
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1037
    .prim "preempt_enable",   -- 1038
    .jmp 1041,   -- 1039
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1040
    .assign "rb" (.var "r"),   -- 1041
    .jmp 1043,   -- 1042
    .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 1207,   -- 1043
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
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1096
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 1097
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 1098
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
    .choose "more" (.lit 2),   -- 1112
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1113
    .br (.eq (.var "cnt") (.lit 0)) 1116,   -- 1114
    .jmp 1126,   -- 1115
    .choose "t" (.lit 9),   -- 1116
    .load "m" (Ref.at "onts" (.var "t")),   -- 1117
    .br (.ne (.var "m") (.var "l")) 1122,   -- 1118
    .choose "t" (.lit 9),   -- 1119
    .load "m" (Ref.at "onts" (.var "t")),   -- 1120
    .jmp 1118,   -- 1121
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1122
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1123
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1124
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1125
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
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1171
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
    .choose "more" (.lit 2),   -- 1185
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1186
    .br (.eq (.var "cnt") (.lit 0)) 1189,   -- 1187
    .jmp 1199,   -- 1188
    .choose "t" (.lit 9),   -- 1189
    .load "m" (Ref.at "onts" (.var "t")),   -- 1190
    .br (.ne (.var "m") (.var "l")) 1195,   -- 1191
    .choose "t" (.lit 9),   -- 1192
    .load "m" (Ref.at "onts" (.var "t")),   -- 1193
    .jmp 1191,   -- 1194
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1195
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1196
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1197
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1198
    .br (.eq (.var "more") (.lit 0)) 1202,   -- 1199
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1200
    .jmp 1202,   -- 1201
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1202
    .prim "preempt_enable",   -- 1203
    .assign "ra" (.var "rb"),   -- 1204
    .assign "rb" (.sym "FD_MAX" 1024),   -- 1205
    .jmp 1043,   -- 1206
    .jmp 1208,   -- 1207
    .jmp 1209,   -- 1208
    .jmp 1306,   -- 1209
    .br (.ne (.var "tab") (.lit 0)) 1306,   -- 1210
    .assign "fdt" (.var "tab"),   -- 1211
    .assign "i" (.lit 0),   -- 1212
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1305,   -- 1213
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
    .br (.and (.lt (.var "i") (.sym "FD_MAX" 1024)) (.eq (.var "f") (.sym "NULL" 0))) 1264,   -- 1254
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1255
    .load "e" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1256
    .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 1262,   -- 1257
    .assign "f" (.var "s"),   -- 1258
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 1259
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 1260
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
    .choose "more" (.lit 2),   -- 1277
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1278
    .br (.eq (.var "cnt") (.lit 0)) 1281,   -- 1279
    .jmp 1291,   -- 1280
    .choose "t" (.lit 9),   -- 1281
    .load "m" (Ref.at "onts" (.var "t")),   -- 1282
    .br (.ne (.var "m") (.var "l")) 1287,   -- 1283
    .choose "t" (.lit 9),   -- 1284
    .load "m" (Ref.at "onts" (.var "t")),   -- 1285
    .jmp 1283,   -- 1286
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1287
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1288
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1289
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1290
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
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1332,   -- 1318
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1319
    .br (.ne (.var "f") (.sym "NULL" 0)) 1329,   -- 1320
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 1321
    .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1322
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1323
    .br (.ne (.var "sn") (.var "ov")) 1328,   -- 1324
    .assign "ov" (.var "sn"),   -- 1325
    .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1326
    .jmp 1324,   -- 1327
    .jmp 1329,   -- 1328
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 1329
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
    .choose "op" (.lit 16),   -- 1345
    .br (.eq (.var "op") (.lit 13)) 1746,   -- 1346
    .choose "fd" (.lit 1025),   -- 1347
    .choose "cloexec" (.lit 2),   -- 1348
    .choose "minfd" (.lit 1025),   -- 1349
    .choose "on" (.lit 2),   -- 1350
    .choose "cmd" (.lit 1031),   -- 1351
    .assign "fdt" (.var "tab"),   -- 1352
    .br (.eq (.var "fdt") (.sym "NULL" 0)) 1355,   -- 1353
    .jmp 1745,   -- 1354
    .assign "f" (.sym "NULL" 0),   -- 1355
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1433,   -- 1356
    .assign "l" (.var "fdt"),   -- 1357
    .assign "me" .cpu,   -- 1358
    .load "self" (Ref.at "current" (.var "me")),   -- 1359
    .br .tt 1396,   -- 1360
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1361
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1365,   -- 1362
    .jmp 1396,   -- 1363
    .jmp 1365,   -- 1364
    .load "st" (Ref.at "state" (.var "old")),   -- 1365
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1369,   -- 1366
    .prim "pause",   -- 1367
    .jmp 1395,   -- 1368
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1369
    .prim "preempt_disable",   -- 1370
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1371
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1372
    .br (.ne (.var "sv") (.var "tk")) 1377,   -- 1373
    .prim "pause",   -- 1374
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1375
    .jmp 1373,   -- 1376
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1377
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1378
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1384,   -- 1379
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1380
    .prim "preempt_enable",   -- 1381
    .jmp 1396,   -- 1382
    .jmp 1395,   -- 1383
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1384
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1385
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1386
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1387
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1388
    .load "st2" (Ref.at "state" (.var "self")),   -- 1389
    .br (.eq (.var "st2") (.lit 0)) 1394,   -- 1390
    .prim "pause",   -- 1391
    .load "st2" (Ref.at "state" (.var "self")),   -- 1392
    .jmp 1390,   -- 1393
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1394
    .jmp 1360,   -- 1395
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1396
    .br (.ne (.var "f") (.sym "NULL" 0)) 1400,   -- 1397
    .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1398
    .jmp 1400,   -- 1399
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1400
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1401
    .br (.eq (.var "w") (.lit 0)) 1405,   -- 1402
    .jmp 1432,   -- 1403
    .jmp 1405,   -- 1404
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1405
    .prim "preempt_disable",   -- 1406
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1407
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1408
    .br (.ne (.var "sv") (.var "tk")) 1413,   -- 1409
    .prim "pause",   -- 1410
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1411
    .jmp 1409,   -- 1412
    .choose "more" (.lit 2),   -- 1413
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1414
    .br (.eq (.var "cnt") (.lit 0)) 1417,   -- 1415
    .jmp 1427,   -- 1416
    .choose "t" (.lit 9),   -- 1417
    .load "m" (Ref.at "onts" (.var "t")),   -- 1418
    .br (.ne (.var "m") (.var "l")) 1423,   -- 1419
    .choose "t" (.lit 9),   -- 1420
    .load "m" (Ref.at "onts" (.var "t")),   -- 1421
    .jmp 1419,   -- 1422
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1423
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1424
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1425
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1426
    .br (.eq (.var "more") (.lit 0)) 1430,   -- 1427
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1428
    .jmp 1430,   -- 1429
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1430
    .prim "preempt_enable",   -- 1431
    .jmp 1433,   -- 1432
    .assign "hf" (.var "f"),   -- 1433
    .br (.eq (.var "hf") (.sym "NULL" 0)) 1436,   -- 1434
    .jmp 1745,   -- 1435
    .choose "rf" (.lit 2),   -- 1436
    .br (.and (.ne (.var "rf") (.lit 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD" 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030)) (.and (.ne (.var "cmd") (.sym "F_GETFD" 1)) (.and (.ne (.var "cmd") (.sym "F_SETFD" 2)) (.ne (.var "cmd") (.sym "F_GETFL" 3))))))) 1445,   -- 1437
    .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1438
    .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1439
    .br (.ne (.var "sn") (.var "ov")) 1444,   -- 1440
    .assign "ov" (.var "sn"),   -- 1441
    .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1442
    .jmp 1440,   -- 1443
    .jmp 1745,   -- 1444
    .br (.or (.eq (.var "cmd") (.sym "F_DUPFD" 0)) (.eq (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030))) 1574,   -- 1445
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1446
    .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1564,   -- 1447
    .assign "l" (.var "fdt"),   -- 1448
    .assign "me" .cpu,   -- 1449
    .load "self" (Ref.at "current" (.var "me")),   -- 1450
    .br .tt 1487,   -- 1451
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1452
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1456,   -- 1453
    .jmp 1487,   -- 1454
    .jmp 1456,   -- 1455
    .load "st" (Ref.at "state" (.var "old")),   -- 1456
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1460,   -- 1457
    .prim "pause",   -- 1458
    .jmp 1486,   -- 1459
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1460
    .prim "preempt_disable",   -- 1461
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1462
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1463
    .br (.ne (.var "sv") (.var "tk")) 1468,   -- 1464
    .prim "pause",   -- 1465
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1466
    .jmp 1464,   -- 1467
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1468
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1469
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1475,   -- 1470
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1471
    .prim "preempt_enable",   -- 1472
    .jmp 1487,   -- 1473
    .jmp 1486,   -- 1474
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1475
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1476
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1477
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1478
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1479
    .load "st2" (Ref.at "state" (.var "self")),   -- 1480
    .br (.eq (.var "st2") (.lit 0)) 1485,   -- 1481
    .prim "pause",   -- 1482
    .load "st2" (Ref.at "state" (.var "self")),   -- 1483
    .jmp 1481,   -- 1484
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1485
    .jmp 1451,   -- 1486
    .assign "i" (.var "minfd"),   -- 1487
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1531,   -- 1488
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1489
    .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1490
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1529,   -- 1491
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 1492
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 1493
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1494
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1495
    .br (.eq (.var "w") (.lit 0)) 1499,   -- 1496
    .jmp 1526,   -- 1497
    .jmp 1499,   -- 1498
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1499
    .prim "preempt_disable",   -- 1500
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1501
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1502
    .br (.ne (.var "sv") (.var "tk")) 1507,   -- 1503
    .prim "pause",   -- 1504
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1505
    .jmp 1503,   -- 1506
    .choose "more" (.lit 2),   -- 1507
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1508
    .br (.eq (.var "cnt") (.lit 0)) 1511,   -- 1509
    .jmp 1521,   -- 1510
    .choose "t" (.lit 9),   -- 1511
    .load "m" (Ref.at "onts" (.var "t")),   -- 1512
    .br (.ne (.var "m") (.var "l")) 1517,   -- 1513
    .choose "t" (.lit 9),   -- 1514
    .load "m" (Ref.at "onts" (.var "t")),   -- 1515
    .jmp 1513,   -- 1516
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1517
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1518
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1519
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1520
    .br (.eq (.var "more") (.lit 0)) 1524,   -- 1521
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1522
    .jmp 1524,   -- 1523
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1524
    .prim "preempt_enable",   -- 1525
    .assign "r" (.var "i"),   -- 1526
    .jmp 1565,   -- 1527
    .jmp 1529,   -- 1528
    .assign "i" (.add (.var "i") (.lit 1)),   -- 1529
    .jmp 1488,   -- 1530
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1531
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1532
    .br (.eq (.var "w") (.lit 0)) 1536,   -- 1533
    .jmp 1563,   -- 1534
    .jmp 1536,   -- 1535
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1536
    .prim "preempt_disable",   -- 1537
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1538
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1539
    .br (.ne (.var "sv") (.var "tk")) 1544,   -- 1540
    .prim "pause",   -- 1541
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1542
    .jmp 1540,   -- 1543
    .choose "more" (.lit 2),   -- 1544
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1545
    .br (.eq (.var "cnt") (.lit 0)) 1548,   -- 1546
    .jmp 1558,   -- 1547
    .choose "t" (.lit 9),   -- 1548
    .load "m" (Ref.at "onts" (.var "t")),   -- 1549
    .br (.ne (.var "m") (.var "l")) 1554,   -- 1550
    .choose "t" (.lit 9),   -- 1551
    .load "m" (Ref.at "onts" (.var "t")),   -- 1552
    .jmp 1550,   -- 1553
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1554
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1555
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1556
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1557
    .br (.eq (.var "more") (.lit 0)) 1561,   -- 1558
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1559
    .jmp 1561,   -- 1560
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1561
    .prim "preempt_enable",   -- 1562
    .jmp 1565,   -- 1563
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1564
    .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "r")) 1573,   -- 1565
    .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1566
    .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1567
    .br (.ne (.var "sn") (.var "ov")) 1572,   -- 1568
    .assign "ov" (.var "sn"),   -- 1569
    .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1570
    .jmp 1568,   -- 1571
    .jmp 1573,   -- 1572
    .jmp 1745,   -- 1573
    .br (.eq (.var "cmd") (.sym "F_GETFD" 1)) 1654,   -- 1574
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1575
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1653,   -- 1576
    .assign "l" (.var "fdt"),   -- 1577
    .assign "me" .cpu,   -- 1578
    .load "self" (Ref.at "current" (.var "me")),   -- 1579
    .br .tt 1616,   -- 1580
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1581
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1585,   -- 1582
    .jmp 1616,   -- 1583
    .jmp 1585,   -- 1584
    .load "st" (Ref.at "state" (.var "old")),   -- 1585
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1589,   -- 1586
    .prim "pause",   -- 1587
    .jmp 1615,   -- 1588
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1589
    .prim "preempt_disable",   -- 1590
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1591
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1592
    .br (.ne (.var "sv") (.var "tk")) 1597,   -- 1593
    .prim "pause",   -- 1594
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1595
    .jmp 1593,   -- 1596
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1597
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1598
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1604,   -- 1599
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1600
    .prim "preempt_enable",   -- 1601
    .jmp 1616,   -- 1602
    .jmp 1615,   -- 1603
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1604
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1605
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1606
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1607
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1608
    .load "st2" (Ref.at "state" (.var "self")),   -- 1609
    .br (.eq (.var "st2") (.lit 0)) 1614,   -- 1610
    .prim "pause",   -- 1611
    .load "st2" (Ref.at "state" (.var "self")),   -- 1612
    .jmp 1610,   -- 1613
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1614
    .jmp 1580,   -- 1615
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1616
    .br (.ne (.var "f") (.sym "NULL" 0)) 1620,   -- 1617
    .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1618
    .jmp 1620,   -- 1619
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1620
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1621
    .br (.eq (.var "w") (.lit 0)) 1625,   -- 1622
    .jmp 1652,   -- 1623
    .jmp 1625,   -- 1624
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1625
    .prim "preempt_disable",   -- 1626
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1627
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1628
    .br (.ne (.var "sv") (.var "tk")) 1633,   -- 1629
    .prim "pause",   -- 1630
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1631
    .jmp 1629,   -- 1632
    .choose "more" (.lit 2),   -- 1633
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1634
    .br (.eq (.var "cnt") (.lit 0)) 1637,   -- 1635
    .jmp 1647,   -- 1636
    .choose "t" (.lit 9),   -- 1637
    .load "m" (Ref.at "onts" (.var "t")),   -- 1638
    .br (.ne (.var "m") (.var "l")) 1643,   -- 1639
    .choose "t" (.lit 9),   -- 1640
    .load "m" (Ref.at "onts" (.var "t")),   -- 1641
    .jmp 1639,   -- 1642
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1643
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1644
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1645
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1646
    .br (.eq (.var "more") (.lit 0)) 1650,   -- 1647
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1648
    .jmp 1650,   -- 1649
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1650
    .prim "preempt_enable",   -- 1651
    .jmp 1653,   -- 1652
    .jmp 1739,   -- 1653
    .br (.eq (.var "cmd") (.sym "F_SETFD" 2)) 1735,   -- 1654
    .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1655
    .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1734,   -- 1656
    .assign "l" (.var "fdt"),   -- 1657
    .assign "me" .cpu,   -- 1658
    .load "self" (Ref.at "current" (.var "me")),   -- 1659
    .br .tt 1696,   -- 1660
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1661
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1665,   -- 1662
    .jmp 1696,   -- 1663
    .jmp 1665,   -- 1664
    .load "st" (Ref.at "state" (.var "old")),   -- 1665
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1669,   -- 1666
    .prim "pause",   -- 1667
    .jmp 1695,   -- 1668
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1669
    .prim "preempt_disable",   -- 1670
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1671
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1672
    .br (.ne (.var "sv") (.var "tk")) 1677,   -- 1673
    .prim "pause",   -- 1674
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1675
    .jmp 1673,   -- 1676
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1677
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1678
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1684,   -- 1679
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1680
    .prim "preempt_enable",   -- 1681
    .jmp 1696,   -- 1682
    .jmp 1695,   -- 1683
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1684
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1685
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1686
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1687
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1688
    .load "st2" (Ref.at "state" (.var "self")),   -- 1689
    .br (.eq (.var "st2") (.lit 0)) 1694,   -- 1690
    .prim "pause",   -- 1691
    .load "st2" (Ref.at "state" (.var "self")),   -- 1692
    .jmp 1690,   -- 1693
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1694
    .jmp 1660,   -- 1695
    .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1696
    .br (.ne (.var "f") (.sym "NULL" 0)) 1701,   -- 1697
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 1698
    .assign "r" (.lit 0),   -- 1699
    .jmp 1701,   -- 1700
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1701
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1702
    .br (.eq (.var "w") (.lit 0)) 1706,   -- 1703
    .jmp 1733,   -- 1704
    .jmp 1706,   -- 1705
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1706
    .prim "preempt_disable",   -- 1707
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1708
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1709
    .br (.ne (.var "sv") (.var "tk")) 1714,   -- 1710
    .prim "pause",   -- 1711
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1712
    .jmp 1710,   -- 1713
    .choose "more" (.lit 2),   -- 1714
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1715
    .br (.eq (.var "cnt") (.lit 0)) 1718,   -- 1716
    .jmp 1728,   -- 1717
    .choose "t" (.lit 9),   -- 1718
    .load "m" (Ref.at "onts" (.var "t")),   -- 1719
    .br (.ne (.var "m") (.var "l")) 1724,   -- 1720
    .choose "t" (.lit 9),   -- 1721
    .load "m" (Ref.at "onts" (.var "t")),   -- 1722
    .jmp 1720,   -- 1723
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1724
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1725
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1726
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1727
    .br (.eq (.var "more") (.lit 0)) 1731,   -- 1728
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1729
    .jmp 1731,   -- 1730
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1731
    .prim "preempt_enable",   -- 1732
    .jmp 1734,   -- 1733
    .jmp 1739,   -- 1734
    .br (.eq (.var "cmd") (.sym "F_GETFL" 3)) 1737,   -- 1735
    .jmp 1739,   -- 1736
    .br (.eq (.var "cmd") (.sym "F_SETFL" 4)) 1739,   -- 1737
    .jmp 1739,   -- 1738
    .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1739
    .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1740
    .br (.ne (.var "sn") (.var "ov")) 1745,   -- 1741
    .assign "ov" (.var "sn"),   -- 1742
    .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1743
    .jmp 1741,   -- 1744
    .jmp 2456,   -- 1745
    .br (.eq (.var "op") (.lit 14)) 2456,   -- 1746
    .assign "fdt" (.var "tab"),   -- 1747
    .br (.eq (.var "fdt") (.sym "NULL" 0)) 1751,   -- 1748
    .assign "pr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 1749
    .jmp 2127,   -- 1750
    .choose "fl" (.lit 2),   -- 1751
    .br (.eq (.var "fl") (.lit 0)) 1755,   -- 1752
    .assign "pr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1753
    .jmp 2127,   -- 1754
    .choose "nf" (.lit 3),   -- 1755
    .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1756
    .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1757
    .br (.eq (.var "ok") (.lit 0)) 1775,   -- 1758
    .assign "fa" (.var "nf"),   -- 1759
    .choose "nf" (.lit 3),   -- 1760
    .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1761
    .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1762
    .br (.eq (.var "ok") (.lit 0)) 1767,   -- 1763
    .assign "fb" (.var "nf"),   -- 1764
    .assign "pr" (.lit 0),   -- 1765
    .jmp 1774,   -- 1766
    .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1767
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1768
    .br (.ne (.var "sn") (.var "ov")) 1773,   -- 1769
    .assign "ov" (.var "sn"),   -- 1770
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1771
    .jmp 1769,   -- 1772
    .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 1773
    .jmp 1776,   -- 1774
    .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 1775
    .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 2127,   -- 1776
    .assign "minfd" (.lit 0),   -- 1777
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1778
    .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1895,   -- 1779
    .assign "l" (.var "fdt"),   -- 1780
    .assign "me" .cpu,   -- 1781
    .load "self" (Ref.at "current" (.var "me")),   -- 1782
    .br .tt 1819,   -- 1783
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1784
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1788,   -- 1785
    .jmp 1819,   -- 1786
    .jmp 1788,   -- 1787
    .load "st" (Ref.at "state" (.var "old")),   -- 1788
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1792,   -- 1789
    .prim "pause",   -- 1790
    .jmp 1818,   -- 1791
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1792
    .prim "preempt_disable",   -- 1793
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1794
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1795
    .br (.ne (.var "sv") (.var "tk")) 1800,   -- 1796
    .prim "pause",   -- 1797
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1798
    .jmp 1796,   -- 1799
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1800
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1801
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1807,   -- 1802
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1803
    .prim "preempt_enable",   -- 1804
    .jmp 1819,   -- 1805
    .jmp 1818,   -- 1806
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1807
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1808
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1809
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1810
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1811
    .load "st2" (Ref.at "state" (.var "self")),   -- 1812
    .br (.eq (.var "st2") (.lit 0)) 1817,   -- 1813
    .prim "pause",   -- 1814
    .load "st2" (Ref.at "state" (.var "self")),   -- 1815
    .jmp 1813,   -- 1816
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1817
    .jmp 1783,   -- 1818
    .assign "i" (.var "minfd"),   -- 1819
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1862,   -- 1820
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1821
    .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1822
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1860,   -- 1823
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 1824
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1825
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1826
    .br (.eq (.var "w") (.lit 0)) 1830,   -- 1827
    .jmp 1857,   -- 1828
    .jmp 1830,   -- 1829
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1830
    .prim "preempt_disable",   -- 1831
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1832
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1833
    .br (.ne (.var "sv") (.var "tk")) 1838,   -- 1834
    .prim "pause",   -- 1835
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1836
    .jmp 1834,   -- 1837
    .choose "more" (.lit 2),   -- 1838
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1839
    .br (.eq (.var "cnt") (.lit 0)) 1842,   -- 1840
    .jmp 1852,   -- 1841
    .choose "t" (.lit 9),   -- 1842
    .load "m" (Ref.at "onts" (.var "t")),   -- 1843
    .br (.ne (.var "m") (.var "l")) 1848,   -- 1844
    .choose "t" (.lit 9),   -- 1845
    .load "m" (Ref.at "onts" (.var "t")),   -- 1846
    .jmp 1844,   -- 1847
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1848
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1849
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1850
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1851
    .br (.eq (.var "more") (.lit 0)) 1855,   -- 1852
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1853
    .jmp 1855,   -- 1854
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1855
    .prim "preempt_enable",   -- 1856
    .assign "r" (.var "i"),   -- 1857
    .jmp 1896,   -- 1858
    .jmp 1860,   -- 1859
    .assign "i" (.add (.var "i") (.lit 1)),   -- 1860
    .jmp 1820,   -- 1861
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1862
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1863
    .br (.eq (.var "w") (.lit 0)) 1867,   -- 1864
    .jmp 1894,   -- 1865
    .jmp 1867,   -- 1866
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1867
    .prim "preempt_disable",   -- 1868
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1869
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1870
    .br (.ne (.var "sv") (.var "tk")) 1875,   -- 1871
    .prim "pause",   -- 1872
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1873
    .jmp 1871,   -- 1874
    .choose "more" (.lit 2),   -- 1875
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1876
    .br (.eq (.var "cnt") (.lit 0)) 1879,   -- 1877
    .jmp 1889,   -- 1878
    .choose "t" (.lit 9),   -- 1879
    .load "m" (Ref.at "onts" (.var "t")),   -- 1880
    .br (.ne (.var "m") (.var "l")) 1885,   -- 1881
    .choose "t" (.lit 9),   -- 1882
    .load "m" (Ref.at "onts" (.var "t")),   -- 1883
    .jmp 1881,   -- 1884
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1885
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1886
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1887
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1888
    .br (.eq (.var "more") (.lit 0)) 1892,   -- 1889
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1890
    .jmp 1892,   -- 1891
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1892
    .prim "preempt_enable",   -- 1893
    .jmp 1896,   -- 1894
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1895
    .assign "ra" (.var "r"),   -- 1896
    .br (.lt (.var "ra") (.sym "ERR_FIRST" 18446744073709547521)) 2113,   -- 1897
    .assign "minfd" (.lit 0),   -- 1898
    .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1899
    .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 2016,   -- 1900
    .assign "l" (.var "fdt"),   -- 1901
    .assign "me" .cpu,   -- 1902
    .load "self" (Ref.at "current" (.var "me")),   -- 1903
    .br .tt 1940,   -- 1904
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1905
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1909,   -- 1906
    .jmp 1940,   -- 1907
    .jmp 1909,   -- 1908
    .load "st" (Ref.at "state" (.var "old")),   -- 1909
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1913,   -- 1910
    .prim "pause",   -- 1911
    .jmp 1939,   -- 1912
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1913
    .prim "preempt_disable",   -- 1914
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1915
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1916
    .br (.ne (.var "sv") (.var "tk")) 1921,   -- 1917
    .prim "pause",   -- 1918
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1919
    .jmp 1917,   -- 1920
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1921
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1922
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1928,   -- 1923
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1924
    .prim "preempt_enable",   -- 1925
    .jmp 1940,   -- 1926
    .jmp 1939,   -- 1927
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1928
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1929
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1930
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1931
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1932
    .load "st2" (Ref.at "state" (.var "self")),   -- 1933
    .br (.eq (.var "st2") (.lit 0)) 1938,   -- 1934
    .prim "pause",   -- 1935
    .load "st2" (Ref.at "state" (.var "self")),   -- 1936
    .jmp 1934,   -- 1937
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1938
    .jmp 1904,   -- 1939
    .assign "i" (.var "minfd"),   -- 1940
    .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1983,   -- 1941
    .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1942
    .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1943
    .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1981,   -- 1944
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 1945
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1946
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1947
    .br (.eq (.var "w") (.lit 0)) 1951,   -- 1948
    .jmp 1978,   -- 1949
    .jmp 1951,   -- 1950
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1951
    .prim "preempt_disable",   -- 1952
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1953
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1954
    .br (.ne (.var "sv") (.var "tk")) 1959,   -- 1955
    .prim "pause",   -- 1956
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1957
    .jmp 1955,   -- 1958
    .choose "more" (.lit 2),   -- 1959
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1960
    .br (.eq (.var "cnt") (.lit 0)) 1963,   -- 1961
    .jmp 1973,   -- 1962
    .choose "t" (.lit 9),   -- 1963
    .load "m" (Ref.at "onts" (.var "t")),   -- 1964
    .br (.ne (.var "m") (.var "l")) 1969,   -- 1965
    .choose "t" (.lit 9),   -- 1966
    .load "m" (Ref.at "onts" (.var "t")),   -- 1967
    .jmp 1965,   -- 1968
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1969
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1970
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1971
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1972
    .br (.eq (.var "more") (.lit 0)) 1976,   -- 1973
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1974
    .jmp 1976,   -- 1975
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1976
    .prim "preempt_enable",   -- 1977
    .assign "r" (.var "i"),   -- 1978
    .jmp 2017,   -- 1979
    .jmp 1981,   -- 1980
    .assign "i" (.add (.var "i") (.lit 1)),   -- 1981
    .jmp 1941,   -- 1982
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1983
    .load "w" (Ref.at "waiters" (.var "l")),   -- 1984
    .br (.eq (.var "w") (.lit 0)) 1988,   -- 1985
    .jmp 2015,   -- 1986
    .jmp 1988,   -- 1987
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1988
    .prim "preempt_disable",   -- 1989
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1990
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1991
    .br (.ne (.var "sv") (.var "tk")) 1996,   -- 1992
    .prim "pause",   -- 1993
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1994
    .jmp 1992,   -- 1995
    .choose "more" (.lit 2),   -- 1996
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1997
    .br (.eq (.var "cnt") (.lit 0)) 2000,   -- 1998
    .jmp 2010,   -- 1999
    .choose "t" (.lit 9),   -- 2000
    .load "m" (Ref.at "onts" (.var "t")),   -- 2001
    .br (.ne (.var "m") (.var "l")) 2006,   -- 2002
    .choose "t" (.lit 9),   -- 2003
    .load "m" (Ref.at "onts" (.var "t")),   -- 2004
    .jmp 2002,   -- 2005
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2006
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2007
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2008
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2009
    .br (.eq (.var "more") (.lit 0)) 2013,   -- 2010
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2011
    .jmp 2013,   -- 2012
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2013
    .prim "preempt_enable",   -- 2014
    .jmp 2017,   -- 2015
    .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2016
    .assign "rb" (.var "r"),   -- 2017
    .br (.lt (.var "rb") (.sym "ERR_FIRST" 18446744073709547521)) 2026,   -- 2018
    .assign "kT" (.var "fdt"),   -- 2019
    .assign "kA" (.var "ra"),   -- 2020
    .assign "kB" (.var "rb"),   -- 2021
    .assign "kRd" (.var "fa"),   -- 2022
    .assign "kWr" (.var "fb"),   -- 2023
    .assign "pr" (.lit 0),   -- 2024
    .jmp 2112,   -- 2025
    .assign "fd" (.var "ra"),   -- 2026
    .assign "l" (.var "fdt"),   -- 2027
    .assign "me" .cpu,   -- 2028
    .load "self" (Ref.at "current" (.var "me")),   -- 2029
    .br .tt 2066,   -- 2030
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2031
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2035,   -- 2032
    .jmp 2066,   -- 2033
    .jmp 2035,   -- 2034
    .load "st" (Ref.at "state" (.var "old")),   -- 2035
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2039,   -- 2036
    .prim "pause",   -- 2037
    .jmp 2065,   -- 2038
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2039
    .prim "preempt_disable",   -- 2040
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2041
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2042
    .br (.ne (.var "sv") (.var "tk")) 2047,   -- 2043
    .prim "pause",   -- 2044
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2045
    .jmp 2043,   -- 2046
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2047
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2048
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2054,   -- 2049
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2050
    .prim "preempt_enable",   -- 2051
    .jmp 2066,   -- 2052
    .jmp 2065,   -- 2053
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2054
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2055
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2056
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2057
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2058
    .load "st2" (Ref.at "state" (.var "self")),   -- 2059
    .br (.eq (.var "st2") (.lit 0)) 2064,   -- 2060
    .prim "pause",   -- 2061
    .load "st2" (Ref.at "state" (.var "self")),   -- 2062
    .jmp 2060,   -- 2063
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2064
    .jmp 2030,   -- 2065
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2066
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2067
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2068
    .br (.eq (.var "w") (.lit 0)) 2072,   -- 2069
    .jmp 2099,   -- 2070
    .jmp 2072,   -- 2071
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2072
    .prim "preempt_disable",   -- 2073
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2074
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2075
    .br (.ne (.var "sv") (.var "tk")) 2080,   -- 2076
    .prim "pause",   -- 2077
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2078
    .jmp 2076,   -- 2079
    .choose "more" (.lit 2),   -- 2080
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2081
    .br (.eq (.var "cnt") (.lit 0)) 2084,   -- 2082
    .jmp 2094,   -- 2083
    .choose "t" (.lit 9),   -- 2084
    .load "m" (Ref.at "onts" (.var "t")),   -- 2085
    .br (.ne (.var "m") (.var "l")) 2090,   -- 2086
    .choose "t" (.lit 9),   -- 2087
    .load "m" (Ref.at "onts" (.var "t")),   -- 2088
    .jmp 2086,   -- 2089
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2090
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2091
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2092
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2093
    .br (.eq (.var "more") (.lit 0)) 2097,   -- 2094
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2095
    .jmp 2097,   -- 2096
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2097
    .prim "preempt_enable",   -- 2098
    .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 2099
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2100
    .br (.ne (.var "sn") (.var "ov")) 2105,   -- 2101
    .assign "ov" (.var "sn"),   -- 2102
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2103
    .jmp 2101,   -- 2104
    .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 2105
    .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2106
    .br (.ne (.var "sn") (.var "ov")) 2111,   -- 2107
    .assign "ov" (.var "sn"),   -- 2108
    .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2109
    .jmp 2107,   -- 2110
    .assign "pr" (.var "rb"),   -- 2111
    .jmp 2126,   -- 2112
    .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 2113
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2114
    .br (.ne (.var "sn") (.var "ov")) 2119,   -- 2115
    .assign "ov" (.var "sn"),   -- 2116
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2117
    .jmp 2115,   -- 2118
    .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 2119
    .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2120
    .br (.ne (.var "sn") (.var "ov")) 2125,   -- 2121
    .assign "ov" (.var "sn"),   -- 2122
    .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2123
    .jmp 2121,   -- 2124
    .assign "pr" (.var "ra"),   -- 2125
    .jmp 2127,   -- 2126
    .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 2455,   -- 2127
    .choose "go" (.lit 2),   -- 2128
    .br (.ne (.var "go") (.lit 0)) 2295,   -- 2129
    .assign "fdt" (.var "kT"),   -- 2130
    .assign "ra" (.var "kA"),   -- 2131
    .assign "rb" (.var "kB"),   -- 2132
    .assign "fa" (.var "kRd"),   -- 2133
    .assign "fb" (.var "kWr"),   -- 2134
    .assign "fd" (.var "ra"),   -- 2135
    .assign "l" (.var "fdt"),   -- 2136
    .assign "me" .cpu,   -- 2137
    .load "self" (Ref.at "current" (.var "me")),   -- 2138
    .br .tt 2175,   -- 2139
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2140
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2144,   -- 2141
    .jmp 2175,   -- 2142
    .jmp 2144,   -- 2143
    .load "st" (Ref.at "state" (.var "old")),   -- 2144
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2148,   -- 2145
    .prim "pause",   -- 2146
    .jmp 2174,   -- 2147
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2148
    .prim "preempt_disable",   -- 2149
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2150
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2151
    .br (.ne (.var "sv") (.var "tk")) 2156,   -- 2152
    .prim "pause",   -- 2153
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2154
    .jmp 2152,   -- 2155
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2156
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2157
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2163,   -- 2158
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2159
    .prim "preempt_enable",   -- 2160
    .jmp 2175,   -- 2161
    .jmp 2174,   -- 2162
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2163
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2164
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2165
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2166
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2167
    .load "st2" (Ref.at "state" (.var "self")),   -- 2168
    .br (.eq (.var "st2") (.lit 0)) 2173,   -- 2169
    .prim "pause",   -- 2170
    .load "st2" (Ref.at "state" (.var "self")),   -- 2171
    .jmp 2169,   -- 2172
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2173
    .jmp 2139,   -- 2174
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2175
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2176
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2177
    .br (.eq (.var "w") (.lit 0)) 2181,   -- 2178
    .jmp 2208,   -- 2179
    .jmp 2181,   -- 2180
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2181
    .prim "preempt_disable",   -- 2182
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2183
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2184
    .br (.ne (.var "sv") (.var "tk")) 2189,   -- 2185
    .prim "pause",   -- 2186
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2187
    .jmp 2185,   -- 2188
    .choose "more" (.lit 2),   -- 2189
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2190
    .br (.eq (.var "cnt") (.lit 0)) 2193,   -- 2191
    .jmp 2203,   -- 2192
    .choose "t" (.lit 9),   -- 2193
    .load "m" (Ref.at "onts" (.var "t")),   -- 2194
    .br (.ne (.var "m") (.var "l")) 2199,   -- 2195
    .choose "t" (.lit 9),   -- 2196
    .load "m" (Ref.at "onts" (.var "t")),   -- 2197
    .jmp 2195,   -- 2198
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2199
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2200
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2201
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2202
    .br (.eq (.var "more") (.lit 0)) 2206,   -- 2203
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2204
    .jmp 2206,   -- 2205
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2206
    .prim "preempt_enable",   -- 2207
    .assign "fd" (.var "rb"),   -- 2208
    .assign "l" (.var "fdt"),   -- 2209
    .assign "me" .cpu,   -- 2210
    .load "self" (Ref.at "current" (.var "me")),   -- 2211
    .br .tt 2248,   -- 2212
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2213
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2217,   -- 2214
    .jmp 2248,   -- 2215
    .jmp 2217,   -- 2216
    .load "st" (Ref.at "state" (.var "old")),   -- 2217
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2221,   -- 2218
    .prim "pause",   -- 2219
    .jmp 2247,   -- 2220
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2221
    .prim "preempt_disable",   -- 2222
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2223
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2224
    .br (.ne (.var "sv") (.var "tk")) 2229,   -- 2225
    .prim "pause",   -- 2226
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2227
    .jmp 2225,   -- 2228
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2229
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2230
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2236,   -- 2231
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2232
    .prim "preempt_enable",   -- 2233
    .jmp 2248,   -- 2234
    .jmp 2247,   -- 2235
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2236
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2237
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2238
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2239
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2240
    .load "st2" (Ref.at "state" (.var "self")),   -- 2241
    .br (.eq (.var "st2") (.lit 0)) 2246,   -- 2242
    .prim "pause",   -- 2243
    .load "st2" (Ref.at "state" (.var "self")),   -- 2244
    .jmp 2242,   -- 2245
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2246
    .jmp 2212,   -- 2247
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2248
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2249
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2250
    .br (.eq (.var "w") (.lit 0)) 2254,   -- 2251
    .jmp 2281,   -- 2252
    .jmp 2254,   -- 2253
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2254
    .prim "preempt_disable",   -- 2255
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2256
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2257
    .br (.ne (.var "sv") (.var "tk")) 2262,   -- 2258
    .prim "pause",   -- 2259
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2260
    .jmp 2258,   -- 2261
    .choose "more" (.lit 2),   -- 2262
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2263
    .br (.eq (.var "cnt") (.lit 0)) 2266,   -- 2264
    .jmp 2276,   -- 2265
    .choose "t" (.lit 9),   -- 2266
    .load "m" (Ref.at "onts" (.var "t")),   -- 2267
    .br (.ne (.var "m") (.var "l")) 2272,   -- 2268
    .choose "t" (.lit 9),   -- 2269
    .load "m" (Ref.at "onts" (.var "t")),   -- 2270
    .jmp 2268,   -- 2271
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2272
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2273
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2274
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2275
    .br (.eq (.var "more") (.lit 0)) 2279,   -- 2276
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2277
    .jmp 2279,   -- 2278
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2279
    .prim "preempt_enable",   -- 2280
    .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 2281
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2282
    .br (.ne (.var "sn") (.var "ov")) 2287,   -- 2283
    .assign "ov" (.var "sn"),   -- 2284
    .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2285
    .jmp 2283,   -- 2286
    .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 2287
    .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2288
    .br (.ne (.var "sn") (.var "ov")) 2293,   -- 2289
    .assign "ov" (.var "sn"),   -- 2290
    .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2291
    .jmp 2289,   -- 2292
    .assign "pr" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2293
    .jmp 2454,   -- 2294
    .assign "fdt" (.var "kT"),   -- 2295
    .assign "ra" (.var "kA"),   -- 2296
    .assign "rb" (.var "kB"),   -- 2297
    .assign "fa" (.var "kRd"),   -- 2298
    .assign "fb" (.var "kWr"),   -- 2299
    .assign "fd" (.var "ra"),   -- 2300
    .assign "f" (.var "fa"),   -- 2301
    .choose "cloexec" (.lit 2),   -- 2302
    .assign "l" (.var "fdt"),   -- 2303
    .assign "me" .cpu,   -- 2304
    .load "self" (Ref.at "current" (.var "me")),   -- 2305
    .br .tt 2342,   -- 2306
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2307
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2311,   -- 2308
    .jmp 2342,   -- 2309
    .jmp 2311,   -- 2310
    .load "st" (Ref.at "state" (.var "old")),   -- 2311
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2315,   -- 2312
    .prim "pause",   -- 2313
    .jmp 2341,   -- 2314
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2315
    .prim "preempt_disable",   -- 2316
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2317
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2318
    .br (.ne (.var "sv") (.var "tk")) 2323,   -- 2319
    .prim "pause",   -- 2320
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2321
    .jmp 2319,   -- 2322
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2323
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2324
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2330,   -- 2325
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2326
    .prim "preempt_enable",   -- 2327
    .jmp 2342,   -- 2328
    .jmp 2341,   -- 2329
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2330
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2331
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2332
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2333
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2334
    .load "st2" (Ref.at "state" (.var "self")),   -- 2335
    .br (.eq (.var "st2") (.lit 0)) 2340,   -- 2336
    .prim "pause",   -- 2337
    .load "st2" (Ref.at "state" (.var "self")),   -- 2338
    .jmp 2336,   -- 2339
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2340
    .jmp 2306,   -- 2341
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2342
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 2343
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 2344
    .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2345
    .load "w" (Ref.at "waiters" (.var "l")),   -- 2346
    .br (.eq (.var "w") (.lit 0)) 2350,   -- 2347
    .jmp 2377,   -- 2348
    .jmp 2350,   -- 2349
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2350
    .prim "preempt_disable",   -- 2351
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2352
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2353
    .br (.ne (.var "sv") (.var "tk")) 2358,   -- 2354
    .prim "pause",   -- 2355
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2356
    .jmp 2354,   -- 2357
    .choose "more" (.lit 2),   -- 2358
    .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2359
    .br (.eq (.var "cnt") (.lit 0)) 2362,   -- 2360
    .jmp 2372,   -- 2361
    .choose "t" (.lit 9),   -- 2362
    .load "m" (Ref.at "onts" (.var "t")),   -- 2363
    .br (.ne (.var "m") (.var "l")) 2368,   -- 2364
    .choose "t" (.lit 9),   -- 2365
    .load "m" (Ref.at "onts" (.var "t")),   -- 2366
    .jmp 2364,   -- 2367
    .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2368
    .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2369
    .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2370
    .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2371
    .br (.eq (.var "more") (.lit 0)) 2375,   -- 2372
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2373
    .jmp 2375,   -- 2374
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2375
    .prim "preempt_enable",   -- 2376
    .assign "fd" (.var "rb"),   -- 2377
    .assign "f" (.var "fb"),   -- 2378
    .choose "cloexec" (.lit 2),   -- 2379
    .assign "l" (.var "fdt"),   -- 2380
    .assign "me" .cpu,   -- 2381
    .load "self" (Ref.at "current" (.var "me")),   -- 2382
    .br .tt 2419,   -- 2383
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2384
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2388,   -- 2385
    .jmp 2419,   -- 2386
    .jmp 2388,   -- 2387
    .load "st" (Ref.at "state" (.var "old")),   -- 2388
    .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2392,   -- 2389
    .prim "pause",   -- 2390
    .jmp 2418,   -- 2391
    .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2392
    .prim "preempt_disable",   -- 2393
    .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2394
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2395
    .br (.ne (.var "sv") (.var "tk")) 2400,   -- 2396
    .prim "pause",   -- 2397
    .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2398
    .jmp 2396,   -- 2399
    .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2400
    .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2401
    .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2407,   -- 2402
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2403
    .prim "preempt_enable",   -- 2404
    .jmp 2419,   -- 2405
    .jmp 2418,   -- 2406
    .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2407
    .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2408
    .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2409
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2410
    .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2411
    .load "st2" (Ref.at "state" (.var "self")),   -- 2412
    .br (.eq (.var "st2") (.lit 0)) 2417,   -- 2413
    .prim "pause",   -- 2414
    .load "st2" (Ref.at "state" (.var "self")),   -- 2415
    .jmp 2413,   -- 2416
    .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2417
    .jmp 2383,   -- 2418
    .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2419
    .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 2420
    .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 2421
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
    .jmp 2455,   -- 2454
    .jmp 2456,   -- 2455
    .jmp 2   -- 2456
  ]

set_option maxRecDepth 200000 in
theorem progC_eq : progC = progCL := by decide

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap progA = true := by decide

/-- `simOK`'s test at one concrete pc, over the literals. -/
def simAt (p : Nat) : Bool :=
  match progCL[p]? with
  | some ins => stutterOK rmap p ins || matchOK rmap progAL p ins
  | none => true

/-- A chunk's check, run down the chunk (model/Trie.lean): the
kernel does not walk the listing to each pc. -/
theorem all_simAt (lo n : Nat)
    (h : seqAll (fun p ins => stutterOK rmap p ins || matchOK rmap progAL p ins) lo
      ((progCL.drop lo).take n) = true) : (List.range' lo n).all simAt = true :=
  all_range'_seq (L := progCL) (f := fun p ins => stutterOK rmap p ins || matchOK rmap progAL p ins)
    (fun p a hc => by simp only [simAt, hc]) (fun p hc => by simp only [simAt, hc]) h

/-- A chunk: down the list, the pc map read from its trie. -/
macro "sim_chunk" : tactic =>
  `(tactic| (refine all_simAt _ _ ?_; simp only [rmap_eq]; decide +kernel))

/-! The check in chunks of a hundred pcs, each its own kernel
evaluation, so no one of them holds the whole program's terms. Each
ran the check by index, `progCL[p]?` and `phiTable.getD p` reached by
a walk of `p` steps at every pc: 400 s for the module and 5.3 GB
where this is under a minute and under 1 GB (PLAN.md, X7). -/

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
theorem sim_chunk24 : (List.range' 2400 57).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_ok : simOK rmap progC progA = true := by
  rw [progC_eq, progA_eq]
  unfold simOK
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 2457 := by
    have := List.mem_range.1 hp
    have e : progCL.length = 2457 := by decide +kernel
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
  · exact List.all_eq_true.1 sim_chunk24 p (hmem 2400 57 (by omega) (by omega))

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

/-- A sum over the CPUs seen through a map is the sum over the related
state's, where each CPU's term is the same (stated with the term and
the map apart, so nothing unfolds to match them). -/
theorem cpuSum_abs {f : Cpu → Nat} {cpu cpu' : Fin n → Cpu} (g : Cpu → Cpu)
    (e : ∀ c, f (g (cpu c)) = f (cpu' c)) : cpuSum cpu (fun c => f (g c)) = cpuSum cpu' f := by
  unfold cpuSum; congr 1; exact List.map_congr_left (fun c _ => e c)

/-- The open-file count, as the C has it: a file's count is the number
of descriptor slots naming it across every table, shared or copied,
plus the references the CPUs hold (in an operation, or the caller's). -/
theorem open_file_count {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "fcnt" x = countBelow s.g "slot" x SB + cpuSum s.cpu (fun c => (heldF (rmap.abs c)).count x) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hw "fcnt" x rfl, slots_eq hw x, hi.fcount x hx,
    cpuSum_abs (f := fun c => (heldF c).count x) (cpu' := s'.cpu) rmap.abs
      (fun c => by simp only [hc c, heldF_proj])]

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
      s.g "resv" ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "i") = 0) ∧
    ((rmap.abs (s.cpu c)).pc = 210 →
      s.g "resv" ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "newfd") = 0) := by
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
  · exact hg.inRZ (Or.inl hp)
  · exact hg.r1RZ (Or.inl hp)
  · exact hg.r2RZ hp

/-- A reserved slot is not seen by a get: fd_lookup's load of it
reads no file, so nothing is got. -/
theorem reserved_unseen {s : Sys n} (h : Reach progC (init n) s) (c : Fin n)
    (hp : (rmap.abs (s.cpu c)).pc = 140 ∨ (rmap.abs (s.cpu c)).pc = 141)
    (hr : s.g "resv" ((s.cpu c).l "fdt" * 1024 + (s.cpu c).l "fd") ≠ 0) : (s.cpu c).l "f" = 0 := by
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
