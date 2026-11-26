-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_vinv
import model.Trie

/-!
# files/fdg_tso_data.lean

Written by files/fdg_tso_regen.py from files/fdg.lean's text; do not
edit. The windows of the growing descriptor table's footprint under
x86-TSO, the pcs at which each protected word is accessed, and the
ranges of the invariant's clauses files/fdg_tso.lean cites, each a
Bool of an abstract pc (a pc of `progP`). What they are for is said
in files/fdg_tso.lean.
-/

set_option warningAsError true
-- A range of forty disjuncts is past the default search for its `Decidable`.
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0

namespace Files.Fdg
open Model

namespace T

/-- A section of a table's lock, from the acquire's return to the release. -/
def inL (p : Nat) : Bool :=
  decide ((51 ≤ p ∧ p ≤ 116) ∨ (119 ≤ p ∧ p ≤ 131) ∨ (182 ≤ p ∧ p ≤ 192) ∨ (195 ≤ p ∧ p ≤ 231) ∨
          (235 ≤ p ∧ p ≤ 238) ∨ (262 ≤ p ∧ p ≤ 270) ∨ (290 ≤ p ∧ p ≤ 298) ∨ (328 ≤ p ∧ p ≤ 335) ∨
          (337 ≤ p ∧ p ≤ 373) ∨ (377 ≤ p ∧ p ≤ 381) ∨ (384 ≤ p ∧ p ≤ 392) ∨ (420 ≤ p ∧ p ≤ 428) ∨
          (448 ≤ p ∧ p ≤ 457) ∨ (477 ≤ p ∧ p ≤ 486) ∨ (489 ≤ p ∧ p ≤ 525) ∨ (529 ≤ p ∧ p ≤ 532) ∨
          (551 ≤ p ∧ p ≤ 560) ∨ (563 ≤ p ∧ p ≤ 599) ∨ (603 ≤ p ∧ p ≤ 606) ∨ (634 ≤ p ∧ p ≤ 638) ∨
          (649 ≤ p ∧ p ≤ 651) ∨ (671 ≤ p ∧ p ≤ 687) ∨ (762 ≤ p ∧ p ≤ 770) ∨ (796 ≤ p ∧ p ≤ 806) ∨
          (809 ≤ p ∧ p ≤ 845) ∨ (849 ≤ p ∧ p ≤ 852) ∨ (876 ≤ p ∧ p ≤ 884) ∨ (899 ≤ p ∧ p ≤ 908) ∨
          (965 ≤ p ∧ p ≤ 974) ∨ (977 ≤ p ∧ p ≤ 1013) ∨ (1017 ≤ p ∧ p ≤ 1020) ∨ (1037 ≤ p ∧ p ≤ 1046) ∨
          (1049 ≤ p ∧ p ≤ 1085) ∨ (1089 ≤ p ∧ p ≤ 1092) ∨ (1114 ≤ p ∧ p ≤ 1116) ∨
          (1163 ≤ p ∧ p ≤ 1165) ∨ (1176 ≤ p ∧ p ≤ 1178) ∨ (1210 ≤ p ∧ p ≤ 1214) ∨
          (1227 ≤ p ∧ p ≤ 1231) ∨ (1246 ≤ p ∧ p ≤ 1247))
/-- The last put's teardown, from its first load to the table's free. -/
def inF (p : Nat) : Bool :=
  decide ((709 ≤ p ∧ p ≤ 728))
/-- The allocator's three stores to the table it has claimed. -/
def inA (p : Nat) : Bool :=
  decide ((26 ≤ p ∧ p ≤ 28) ∨ (74 ≤ p ∧ p ≤ 76) ∨ (105 ≤ p ∧ p ≤ 107))
/-- A storage from the allocator in `ns`: from its zeroing to the
claim of its table, its giving back, or the growth's publication. -/
def hN (p : Nat) : Bool :=
  decide ((11 ≤ p ∧ p ≤ 18) ∨ (20 ≤ p ∧ p ≤ 24) ∨ p = 33 ∨ (59 ≤ p ∧ p ≤ 66) ∨ (68 ≤ p ∧ p ≤ 72) ∨
          p = 81 ∨ (90 ≤ p ∧ p ≤ 97) ∨ (99 ≤ p ∧ p ≤ 103) ∨ p = 112 ∨ (203 ≤ p ∧ p ≤ 210) ∨
          (212 ≤ p ∧ p ≤ 225) ∨ (345 ≤ p ∧ p ≤ 352) ∨ (354 ≤ p ∧ p ≤ 367) ∨ (497 ≤ p ∧ p ≤ 504) ∨
          (506 ≤ p ∧ p ≤ 519) ∨ (571 ≤ p ∧ p ≤ 578) ∨ (580 ≤ p ∧ p ≤ 593) ∨ (817 ≤ p ∧ p ≤ 824) ∨
          (826 ≤ p ∧ p ≤ 839) ∨ (985 ≤ p ∧ p ≤ 992) ∨ (994 ≤ p ∧ p ≤ 1007) ∨ (1057 ≤ p ∧ p ≤ 1064) ∨
          (1066 ≤ p ∧ p ≤ 1079))
/-- The allocator's way out with no table: `ns` is given back. -/
def hN2 (p : Nat) : Bool :=
  decide (p = 32 ∨ p = 80 ∨ p = 111)
/-- The storage a growth replaced, in `os`, to its free. -/
def hO (p : Nat) : Bool :=
  decide ((226 ≤ p ∧ p ≤ 227) ∨ (368 ≤ p ∧ p ≤ 369) ∨ (520 ≤ p ∧ p ≤ 521) ∨ (594 ≤ p ∧ p ≤ 595) ∨
          (840 ≤ p ∧ p ≤ 841) ∨ (1008 ≤ p ∧ p ≤ 1009) ∨ (1080 ≤ p ∧ p ≤ 1081))
/-- The storage of a table being freed, in `sl`, at its free. -/
def hS (p : Nat) : Bool :=
  decide (p = 727)
/-- A growth's store of the new storage into the table. -/
def isPub (p : Nat) : Bool :=
  decide (p = 225 ∨ p = 367 ∨ p = 519 ∨ p = 593 ∨ p = 839 ∨ p = 1007 ∨ p = 1079)
/-- The teardown's store that takes the storage out of the table. -/
def isTd (p : Nat) : Bool :=
  decide (p = 726)
/-- The allocator's store of a new table's storage. -/
def inAs (p : Nat) : Bool :=
  decide (p = 27 ∨ p = 75 ∨ p = 106)
/-- After the allocator's store of a new table's count. -/
def newPc (p : Nat) : Bool :=
  decide (p = 29 ∨ p = 77 ∨ p = 108)
/-- The allocator's store of a new table's count. -/
def rNt (p : Nat) : Bool :=
  decide (p = 28 ∨ p = 76 ∨ p = 107)
/-- The get's increment of a count. -/
def rSh (p : Nat) : Bool :=
  decide (p = 143)
/-- The put's load and exchanges of a count. -/
def rPt (p : Nat) : Bool :=
  decide ((700 ≤ p ∧ p ≤ 701) ∨ p = 704)
/-- A storage's word named through `sl`. -/
def sSl (p : Nat) : Bool :=
  decide (p = 122 ∨ p = 127 ∨ (187 ≤ p ∧ p ≤ 188) ∨ (190 ≤ p ∧ p ≤ 191) ∨ p = 265 ∨
          (293 ≤ p ∧ p ≤ 295) ∨ p = 331 ∨ p = 379 ∨ p = 385 ∨ p = 388 ∨ p = 391 ∨ p = 423 ∨ p = 425 ∨
          p = 451 ∨ p = 453 ∨ (482 ≤ p ∧ p ≤ 483) ∨ p = 485 ∨ (556 ≤ p ∧ p ≤ 557) ∨ p = 559 ∨
          (635 ≤ p ∧ p ≤ 637) ∨ p = 650 ∨ (675 ≤ p ∧ p ≤ 676) ∨ (679 ≤ p ∧ p ≤ 680) ∨ p = 713 ∨
          p = 715 ∨ p = 723 ∨ p = 765 ∨ (801 ≤ p ∧ p ≤ 802) ∨ (804 ≤ p ∧ p ≤ 805) ∨ p = 879 ∨ p = 881 ∨
          p = 902 ∨ p = 904 ∨ (970 ≤ p ∧ p ≤ 971) ∨ p = 973 ∨ (1042 ≤ p ∧ p ≤ 1043) ∨ p = 1045 ∨
          p = 1115 ∨ p = 1164 ∨ p = 1177 ∨ (1211 ≤ p ∧ p ≤ 1213) ∨ (1228 ≤ p ∧ p ≤ 1230))
/-- `sl[i]`. -/
def sSlI (p : Nat) : Bool :=
  decide (p = 122 ∨ p = 127 ∨ (187 ≤ p ∧ p ≤ 188) ∨ (190 ≤ p ∧ p ≤ 191) ∨ (482 ≤ p ∧ p ≤ 483) ∨
          p = 485 ∨ (556 ≤ p ∧ p ≤ 557) ∨ p = 559 ∨ (675 ≤ p ∧ p ≤ 676) ∨ (679 ≤ p ∧ p ≤ 680) ∨
          p = 713 ∨ p = 715 ∨ p = 723 ∨ (801 ≤ p ∧ p ≤ 802) ∨ (804 ≤ p ∧ p ≤ 805) ∨
          (970 ≤ p ∧ p ≤ 971) ∨ p = 973 ∨ (1042 ≤ p ∧ p ≤ 1043) ∨ p = 1045)
/-- `sl[fd]`. -/
def sSlFd (p : Nat) : Bool :=
  decide (p = 265 ∨ (293 ≤ p ∧ p ≤ 295) ∨ p = 423 ∨ p = 425 ∨ p = 451 ∨ p = 453 ∨ (635 ≤ p ∧ p ≤ 637) ∨
          p = 650 ∨ p = 765 ∨ p = 879 ∨ p = 881 ∨ p = 902 ∨ p = 904 ∨ p = 1115 ∨ p = 1164 ∨ p = 1177 ∨
          (1211 ≤ p ∧ p ≤ 1213) ∨ (1228 ≤ p ∧ p ≤ 1230))
/-- `sl[newfd]`. -/
def sSlNew (p : Nat) : Bool :=
  decide (p = 379 ∨ p = 385 ∨ p = 388 ∨ p = 391)
/-- `sl[oldfd]`. -/
def sSlOld (p : Nat) : Bool :=
  decide (p = 331)
/-- `nsl[i]`, the copy's new table. -/
def sNslI (p : Nat) : Bool :=
  decide (p = 125 ∨ p = 128)
/-- `ns[j]`, the zeroing and the growth's copy. -/
def sNsJ (p : Nat) : Bool :=
  decide ((13 ≤ p ∧ p ≤ 15) ∨ (61 ≤ p ∧ p ≤ 63) ∨ (92 ≤ p ∧ p ≤ 94) ∨ (205 ≤ p ∧ p ≤ 207) ∨ p = 218 ∨
          p = 220 ∨ p = 222 ∨ (347 ≤ p ∧ p ≤ 349) ∨ p = 360 ∨ p = 362 ∨ p = 364 ∨ (499 ≤ p ∧ p ≤ 501) ∨
          p = 512 ∨ p = 514 ∨ p = 516 ∨ (573 ≤ p ∧ p ≤ 575) ∨ p = 586 ∨ p = 588 ∨ p = 590 ∨
          (819 ≤ p ∧ p ≤ 821) ∨ p = 832 ∨ p = 834 ∨ p = 836 ∨ (987 ≤ p ∧ p ≤ 989) ∨ p = 1000 ∨
          p = 1002 ∨ p = 1004 ∨ (1059 ≤ p ∧ p ≤ 1061) ∨ p = 1072 ∨ p = 1074 ∨ p = 1076)
/-- `os[j]`, the growth's reads of the old storage. -/
def sOsJ (p : Nat) : Bool :=
  decide (p = 217 ∨ p = 219 ∨ p = 221 ∨ p = 359 ∨ p = 361 ∨ p = 363 ∨ p = 511 ∨ p = 513 ∨ p = 515 ∨
          p = 585 ∨ p = 587 ∨ p = 589 ∨ p = 831 ∨ p = 833 ∨ p = 835 ∨ p = 999 ∨ p = 1001 ∨ p = 1003 ∨
          p = 1071 ∨ p = 1073 ∨ p = 1075)
/-- `fdt`'s storage or size. -/
def tFdt (p : Nat) : Bool :=
  decide ((182 ≤ p ∧ p ≤ 183) ∨ p = 214 ∨ (225 ≤ p ∧ p ≤ 226) ∨ p = 235 ∨ (262 ≤ p ∧ p ≤ 263) ∨
          (290 ≤ p ∧ p ≤ 291) ∨ (328 ≤ p ∧ p ≤ 329) ∨ p = 356 ∨ (367 ≤ p ∧ p ≤ 368) ∨ p = 377 ∨
          (420 ≤ p ∧ p ≤ 421) ∨ (448 ≤ p ∧ p ≤ 449) ∨ (477 ≤ p ∧ p ≤ 478) ∨ p = 508 ∨
          (519 ≤ p ∧ p ≤ 520) ∨ p = 529 ∨ (551 ≤ p ∧ p ≤ 552) ∨ p = 582 ∨ (593 ≤ p ∧ p ≤ 594) ∨
          p = 603 ∨ p = 634 ∨ p = 649 ∨ (671 ≤ p ∧ p ≤ 672) ∨ (709 ≤ p ∧ p ≤ 710) ∨ p = 726 ∨
          (762 ≤ p ∧ p ≤ 763) ∨ (796 ≤ p ∧ p ≤ 797) ∨ p = 828 ∨ (839 ≤ p ∧ p ≤ 840) ∨ p = 849 ∨
          (876 ≤ p ∧ p ≤ 877) ∨ (899 ≤ p ∧ p ≤ 900) ∨ (965 ≤ p ∧ p ≤ 966) ∨ p = 996 ∨
          (1007 ≤ p ∧ p ≤ 1008) ∨ p = 1017 ∨ (1037 ≤ p ∧ p ≤ 1038) ∨ p = 1068 ∨ (1079 ≤ p ∧ p ≤ 1080) ∨
          p = 1089 ∨ p = 1114 ∨ p = 1163 ∨ p = 1176 ∨ p = 1210 ∨ p = 1227 ∨ p = 1246)
/-- `src`'s storage or size. -/
def tSrc (p : Nat) : Bool :=
  decide ((51 ≤ p ∧ p ≤ 52))
/-- The copy's load of its new table's storage. -/
def tNtL (p : Nat) : Bool :=
  decide (p = 119)
/-- The copy, from that load to the release of the source. -/
def cpL (p : Nat) : Bool :=
  decide ((119 ≤ p ∧ p ≤ 131))
/-- `zBody`'s pcs. -/
def zB (p : Nat) : Bool :=
  decide ((13 ≤ p ∧ p ≤ 16) ∨ (61 ≤ p ∧ p ≤ 64) ∨ (92 ≤ p ∧ p ≤ 95) ∨ (205 ≤ p ∧ p ≤ 208) ∨
          (347 ≤ p ∧ p ≤ 350) ∨ (499 ≤ p ∧ p ≤ 502) ∨ (573 ≤ p ∧ p ≤ 576) ∨ (819 ≤ p ∧ p ≤ 822) ∨
          (987 ≤ p ∧ p ≤ 990) ∨ (1059 ≤ p ∧ p ≤ 1062))

/-! The ranges of the clauses cited, each the clause's own antecedent. -/

def r_lIn (p : Nat) : Bool :=
  decide (((174 ≤ p ∧ p ≤ 238) ∨ (788 ≤ p ∧ p ≤ 852)))
def r_lLu (p : Nat) : Bool :=
  decide (((254 ≤ p ∧ p ≤ 270) ∨ (754 ≤ p ∧ p ≤ 770)))
def r_lCl (p : Nat) : Bool :=
  decide ((282 ≤ p ∧ p ≤ 298))
def r_lDp (p : Nat) : Bool :=
  decide ((320 ≤ p ∧ p ≤ 392))
def r_lGc (p : Nat) : Bool :=
  decide (((412 ≤ p ∧ p ≤ 428) ∨ (868 ≤ p ∧ p ≤ 884)))
def r_lSc (p : Nat) : Bool :=
  decide (((440 ≤ p ∧ p ≤ 457) ∨ (891 ≤ p ∧ p ≤ 908)))
def r_lCe (p : Nat) : Bool :=
  decide ((663 ≤ p ∧ p ≤ 687))
def r_lR1 (p : Nat) : Bool :=
  decide (((469 ≤ p ∧ p ≤ 532) ∨ (957 ≤ p ∧ p ≤ 1020) ∨ (1029 ≤ p ∧ p ≤ 1092)))
def r_lR2 (p : Nat) : Bool :=
  decide ((543 ≤ p ∧ p ≤ 606))
def r_lCm (p : Nat) : Bool :=
  decide (((626 ≤ p ∧ p ≤ 638) ∨ (1202 ≤ p ∧ p ≤ 1214) ∨ (1219 ≤ p ∧ p ≤ 1231)))
def r_lUr (p : Nat) : Bool :=
  decide (((641 ≤ p ∧ p ≤ 651) ∨ (1106 ≤ p ∧ p ≤ 1116) ∨ (1155 ≤ p ∧ p ≤ 1165) ∨
          (1168 ≤ p ∧ p ≤ 1178)))
def r_lGr (p : Nat) : Bool :=
  decide (((198 ≤ p ∧ p ≤ 236) ∨ (340 ≤ p ∧ p ≤ 378) ∨ (492 ≤ p ∧ p ≤ 530) ∨ (566 ≤ p ∧ p ≤ 604) ∨
          (812 ≤ p ∧ p ≤ 850) ∨ (980 ≤ p ∧ p ≤ 1018) ∨ (1052 ≤ p ∧ p ≤ 1090)))
def r_lSz (p : Nat) : Bool :=
  decide ((1238 ≤ p ∧ p ≤ 1247))
def r_lSrc (p : Nat) : Bool :=
  decide ((43 ≤ p ∧ p ≤ 131))
def r_slF (p : Nat) : Bool :=
  decide (((183 ≤ p ∧ p ≤ 192) ∨ (196 ≤ p ∧ p ≤ 225) ∨ (236 ≤ p ∧ p ≤ 238) ∨ (263 ≤ p ∧ p ≤ 270) ∨
          (291 ≤ p ∧ p ≤ 298) ∨ (329 ≤ p ∧ p ≤ 335) ∨ (338 ≤ p ∧ p ≤ 367) ∨ (378 ≤ p ∧ p ≤ 381) ∨
          (385 ≤ p ∧ p ≤ 392) ∨ (421 ≤ p ∧ p ≤ 428) ∨ (449 ≤ p ∧ p ≤ 457) ∨ (478 ≤ p ∧ p ≤ 486) ∨
          (490 ≤ p ∧ p ≤ 519) ∨ (530 ≤ p ∧ p ≤ 532) ∨ (552 ≤ p ∧ p ≤ 560) ∨ (564 ≤ p ∧ p ≤ 593) ∨
          (604 ≤ p ∧ p ≤ 606) ∨ (635 ≤ p ∧ p ≤ 638) ∨ (650 ≤ p ∧ p ≤ 651) ∨ (672 ≤ p ∧ p ≤ 687) ∨
          (710 ≤ p ∧ p ≤ 726) ∨ (763 ≤ p ∧ p ≤ 770) ∨ (797 ≤ p ∧ p ≤ 806) ∨ (810 ≤ p ∧ p ≤ 839) ∨
          (850 ≤ p ∧ p ≤ 852) ∨ (877 ≤ p ∧ p ≤ 884) ∨ (900 ≤ p ∧ p ≤ 908) ∨ (966 ≤ p ∧ p ≤ 974) ∨
          (978 ≤ p ∧ p ≤ 1007) ∨ (1018 ≤ p ∧ p ≤ 1020) ∨ (1038 ≤ p ∧ p ≤ 1046) ∨
          (1050 ≤ p ∧ p ≤ 1079) ∨ (1090 ≤ p ∧ p ≤ 1092) ∨ (1115 ≤ p ∧ p ≤ 1116) ∨
          (1164 ≤ p ∧ p ≤ 1165) ∨ (1177 ≤ p ∧ p ≤ 1178) ∨ (1211 ≤ p ∧ p ≤ 1214) ∨
          (1228 ≤ p ∧ p ≤ 1231)))
def r_slS (p : Nat) : Bool :=
  decide (((52 ≤ p ∧ p ≤ 116) ∨ (119 ≤ p ∧ p ≤ 131)))
def r_slNZ (p : Nat) : Bool :=
  decide (((52 ≤ p ∧ p ≤ 116) ∨ (119 ≤ p ∧ p ≤ 131) ∨ (183 ≤ p ∧ p ≤ 192) ∨ (196 ≤ p ∧ p ≤ 225) ∨
          (236 ≤ p ∧ p ≤ 238) ∨ (263 ≤ p ∧ p ≤ 270) ∨ (291 ≤ p ∧ p ≤ 298) ∨ (329 ≤ p ∧ p ≤ 335) ∨
          (338 ≤ p ∧ p ≤ 367) ∨ (378 ≤ p ∧ p ≤ 381) ∨ (385 ≤ p ∧ p ≤ 392) ∨ (421 ≤ p ∧ p ≤ 428) ∨
          (449 ≤ p ∧ p ≤ 457) ∨ (478 ≤ p ∧ p ≤ 486) ∨ (490 ≤ p ∧ p ≤ 519) ∨ (530 ≤ p ∧ p ≤ 532) ∨
          (552 ≤ p ∧ p ≤ 560) ∨ (564 ≤ p ∧ p ≤ 593) ∨ (604 ≤ p ∧ p ≤ 606) ∨ (635 ≤ p ∧ p ≤ 638) ∨
          (650 ≤ p ∧ p ≤ 651) ∨ (672 ≤ p ∧ p ≤ 687) ∨ (710 ≤ p ∧ p ≤ 726) ∨ (763 ≤ p ∧ p ≤ 770) ∨
          (797 ≤ p ∧ p ≤ 806) ∨ (810 ≤ p ∧ p ≤ 839) ∨ (850 ≤ p ∧ p ≤ 852) ∨ (877 ≤ p ∧ p ≤ 884) ∨
          (900 ≤ p ∧ p ≤ 908) ∨ (966 ≤ p ∧ p ≤ 974) ∨ (978 ≤ p ∧ p ≤ 1007) ∨ (1018 ≤ p ∧ p ≤ 1020) ∨
          (1038 ≤ p ∧ p ≤ 1046) ∨ (1050 ≤ p ∧ p ≤ 1079) ∨ (1090 ≤ p ∧ p ≤ 1092) ∨
          (1115 ≤ p ∧ p ≤ 1116) ∨ (1164 ≤ p ∧ p ≤ 1165) ∨ (1177 ≤ p ∧ p ≤ 1178) ∨
          (1211 ≤ p ∧ p ≤ 1214) ∨ (1228 ≤ p ∧ p ≤ 1231)))
def r_iLtN (p : Nat) : Bool :=
  decide (((122 ≤ p ∧ p ≤ 129) ∨ (187 ≤ p ∧ p ≤ 191) ∨ p = 196 ∨ (482 ≤ p ∧ p ≤ 485) ∨ p = 490 ∨
          (556 ≤ p ∧ p ≤ 559) ∨ p = 564 ∨ (675 ≤ p ∧ p ≤ 682) ∨ p = 685 ∨ (713 ≤ p ∧ p ≤ 724) ∨
          (801 ≤ p ∧ p ≤ 805) ∨ p = 810 ∨ (970 ≤ p ∧ p ≤ 973) ∨ p = 978 ∨ (1042 ≤ p ∧ p ≤ 1045) ∨
          p = 1050))
def r_nV (p : Nat) : Bool :=
  decide (((53 ≤ p ∧ p ≤ 116) ∨ (119 ≤ p ∧ p ≤ 131) ∨ (184 ≤ p ∧ p ≤ 192) ∨ (196 ≤ p ∧ p ≤ 231) ∨
          (235 ≤ p ∧ p ≤ 238) ∨ (264 ≤ p ∧ p ≤ 270) ∨ (292 ≤ p ∧ p ≤ 298) ∨ (330 ≤ p ∧ p ≤ 335) ∨
          (338 ≤ p ∧ p ≤ 373) ∨ (377 ≤ p ∧ p ≤ 381) ∨ (385 ≤ p ∧ p ≤ 392) ∨ (422 ≤ p ∧ p ≤ 428) ∨
          (450 ≤ p ∧ p ≤ 457) ∨ (479 ≤ p ∧ p ≤ 486) ∨ (490 ≤ p ∧ p ≤ 525) ∨ (529 ≤ p ∧ p ≤ 532) ∨
          (553 ≤ p ∧ p ≤ 560) ∨ (564 ≤ p ∧ p ≤ 599) ∨ (603 ≤ p ∧ p ≤ 606) ∨ (673 ≤ p ∧ p ≤ 687) ∨
          (711 ≤ p ∧ p ≤ 728) ∨ (764 ≤ p ∧ p ≤ 770) ∨ (798 ≤ p ∧ p ≤ 806) ∨ (810 ≤ p ∧ p ≤ 845) ∨
          (849 ≤ p ∧ p ≤ 852) ∨ (878 ≤ p ∧ p ≤ 884) ∨ (901 ≤ p ∧ p ≤ 908) ∨ (967 ≤ p ∧ p ≤ 974) ∨
          (978 ≤ p ∧ p ≤ 1013) ∨ (1017 ≤ p ∧ p ≤ 1020) ∨ (1039 ≤ p ∧ p ≤ 1046) ∨
          (1050 ≤ p ∧ p ≤ 1085) ∨ (1089 ≤ p ∧ p ≤ 1092)))
def r_iTd2 (p : Nat) : Bool :=
  decide ((713 ≤ p ∧ p ≤ 724))
def r_fdLtN (p : Nat) : Bool :=
  decide (((265 ≤ p ∧ p ≤ 269) ∨ (293 ≤ p ∧ p ≤ 296) ∨ (423 ≤ p ∧ p ≤ 427) ∨ (451 ≤ p ∧ p ≤ 456) ∨
          (765 ≤ p ∧ p ≤ 769) ∨ (879 ≤ p ∧ p ≤ 883) ∨ (902 ≤ p ∧ p ≤ 907)))
def r_fdRa (p : Nat) : Bool :=
  decide (((613 ≤ p ∧ p ≤ 652) ∨ (1105 ≤ p ∧ p ≤ 1116) ∨ (1154 ≤ p ∧ p ≤ 1165) ∨
          (1199 ≤ p ∧ p ≤ 1214)))
def r_raB (p : Nat) : Bool :=
  decide (((537 ≤ p ∧ p ≤ 610) ∨ (612 ≤ p ∧ p ≤ 652) ∨ (1025 ≤ p ∧ p ≤ 1129) ∨ (1146 ≤ p ∧ p ≤ 1232)))
def r_fdRb (p : Nat) : Bool :=
  decide (((1167 ≤ p ∧ p ≤ 1178) ∨ (1216 ≤ p ∧ p ≤ 1231)))
def r_rbB (p : Nat) : Bool :=
  decide (((1097 ≤ p ∧ p ≤ 1103) ∨ (1146 ≤ p ∧ p ≤ 1232)))
def r_newLtN (p : Nat) : Bool :=
  decide ((p = 339 ∨ (379 ≤ p ∧ p ≤ 380) ∨ (385 ≤ p ∧ p ≤ 391)))
def r_oldLtN (p : Nat) : Bool :=
  decide ((p = 331))
def r_cpNsl (p : Nat) : Bool :=
  decide ((120 ≤ p ∧ p ≤ 131))
def r_ntNZ (p : Nat) : Bool :=
  decide (((24 ≤ p ∧ p ≤ 29) ∨ (72 ≤ p ∧ p ≤ 77) ∨ (103 ≤ p ∧ p ≤ 108) ∨ (119 ≤ p ∧ p ≤ 131)))
def r_nsNZ (p : Nat) : Bool :=
  decide (((9 ≤ p ∧ p ≤ 18) ∨ (22 ≤ p ∧ p ≤ 35) ∨ (57 ≤ p ∧ p ≤ 66) ∨ (70 ≤ p ∧ p ≤ 83) ∨
          (88 ≤ p ∧ p ≤ 97) ∨ (101 ≤ p ∧ p ≤ 114) ∨ (201 ≤ p ∧ p ≤ 210) ∨ (214 ≤ p ∧ p ≤ 229) ∨
          (343 ≤ p ∧ p ≤ 352) ∨ (356 ≤ p ∧ p ≤ 371) ∨ (495 ≤ p ∧ p ≤ 504) ∨ (508 ≤ p ∧ p ≤ 523) ∨
          (569 ≤ p ∧ p ≤ 578) ∨ (582 ≤ p ∧ p ≤ 597) ∨ (815 ≤ p ∧ p ≤ 824) ∨ (828 ≤ p ∧ p ≤ 843) ∨
          (983 ≤ p ∧ p ≤ 992) ∨ (996 ≤ p ∧ p ≤ 1011) ∨ (1055 ≤ p ∧ p ≤ 1064) ∨ (1068 ≤ p ∧ p ≤ 1083)))
def r_gJ2 (p : Nat) : Bool :=
  decide (((217 ≤ p ∧ p ≤ 223) ∨ (359 ≤ p ∧ p ≤ 365) ∨ (511 ≤ p ∧ p ≤ 517) ∨ (585 ≤ p ∧ p ≤ 591) ∨
          (831 ≤ p ∧ p ≤ 837) ∨ (999 ≤ p ∧ p ≤ 1005) ∨ (1071 ≤ p ∧ p ≤ 1077)))
def r_gOs (p : Nat) : Bool :=
  decide (((215 ≤ p ∧ p ≤ 225) ∨ (357 ≤ p ∧ p ≤ 367) ∨ (509 ≤ p ∧ p ≤ 519) ∨ (583 ≤ p ∧ p ≤ 593) ∨
          (829 ≤ p ∧ p ≤ 839) ∨ (997 ≤ p ∧ p ≤ 1007) ∨ (1069 ≤ p ∧ p ≤ 1079)))
def r_fdtPt (p : Nat) : Bool :=
  decide ((700 ≤ p ∧ p ≤ 728))

end T

/-- A CPU inside a section holds the lock. -/
theorem inL_holds {c : Cpu} (h : T.inL c.pc = true) : holdsL c := by
  simp only [T.inL, decide_eq_true_eq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hold_hCp (by unfold hCp; omega)
  · exact hold_hCp (by unfold hCp; omega)
  · exact hold_hIn (by unfold hIn; omega)
  · exact hold_hIn (by unfold hIn; omega)
  · exact hold_hIn (by unfold hIn; omega)
  · exact hold_hLu (by unfold hLu; omega)
  · exact hold_hCl (by unfold hCl; omega)
  · exact hold_hDp (by unfold hDp; omega)
  · exact hold_hDp (by unfold hDp; omega)
  · exact hold_hDp (by unfold hDp; omega)
  · exact hold_hDp (by unfold hDp; omega)
  · exact hold_hGc (by unfold hGc; omega)
  · exact hold_hSc (by unfold hSc; omega)
  · exact hold_hR1 (by unfold hR1; omega)
  · exact hold_hR1 (by unfold hR1; omega)
  · exact hold_hR1 (by unfold hR1; omega)
  · exact hold_hR2 (by unfold hR2; omega)
  · exact hold_hR2 (by unfold hR2; omega)
  · exact hold_hR2 (by unfold hR2; omega)
  · exact hold_hCm (by unfold hCm; omega)
  · exact hold_hUr (by unfold hUr; omega)
  · exact hold_hCe (by unfold hCe; omega)
  · exact hold_hLu (by unfold hLu; omega)
  · exact hold_hIn (by unfold hIn; omega)
  · exact hold_hIn (by unfold hIn; omega)
  · exact hold_hIn (by unfold hIn; omega)
  · exact hold_hGc (by unfold hGc; omega)
  · exact hold_hSc (by unfold hSc; omega)
  · exact hold_hR1 (by unfold hR1; omega)
  · exact hold_hR1 (by unfold hR1; omega)
  · exact hold_hR1 (by unfold hR1; omega)
  · exact hold_hR1 (by unfold hR1; omega)
  · exact hold_hR1 (by unfold hR1; omega)
  · exact hold_hR1 (by unfold hR1; omega)
  · exact hold_hUr (by unfold hUr; omega)
  · exact hold_hUr (by unfold hUr; omega)
  · exact hold_hUr (by unfold hUr; omega)
  · exact hold_hCm (by unfold hCm; omega)
  · exact hold_hCm (by unfold hCm; omega)
  · exact hold_hSz (by unfold hSz; omega)

/-- A storage the footprint has in `ns` is in its CPU's hand. -/
theorem hN_sownN {c : Cpu} (h : T.hN c.pc = true) : sownN c := by
  simp only [T.hN, decide_eq_true_eq] at h
  unfold sownN
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))))))))))))))))))))))))))))))

/-- At the allocator's way out with no table, the same. -/
theorem hN2_sownN {c : Cpu} (h : T.hN2 c.pc = true) (h0 : c.l "nt" = 0) : sownN c := by
  simp only [T.hN2, decide_eq_true_eq] at h
  unfold sownN
  rcases h with h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h0⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h0⟩))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h0⟩)))))))))))))))))

end Files.Fdg
