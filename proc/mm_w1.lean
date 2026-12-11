-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm_step

/-!
# proc/mm_w1.lean

proc/mm_inv.lean's invariant across a step of each instruction of
proc/mm.lean's program that writes no shared word, pcs 2 to 136
(proc/mm_step.lean has the lemma and the tactics; PLAN.md, p7 and
PEB-1121): an assignment, a load, a jump or a label by `mm_loc`, a
branch by `mm_br`, a `choose` by `mm_ch`, and the two jumps after a
`ret` that no run reaches by `mm_dead`. The instructions that write a
shared word are proc/mm_w3.lean's and mm_w4.lean's.
-/

set_option warningAsError true
set_option maxRecDepth 16000
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Proc.Mm
open Model

variable {n : Nat}

theorem st2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 2) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st3 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 3) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st4 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 4) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st5 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 5) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st6 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 6) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st7 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 7) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st9 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 9) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st10 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 10) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st11 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 11) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st13 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 13) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st14 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 14) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st15 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 15) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st16 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 16) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st17 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 17) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st18 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 18) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st19 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 19) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st20 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 20) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st21 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 21) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st22 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 22) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st24 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 24) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st26 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 26) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st27 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 27) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st28 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 28) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st29 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 29) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st32 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 32) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st33 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 33) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st34 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 34) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st36 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 36) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st37 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 37) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st38 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 38) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st39 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 39) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st41 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 41) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st42 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 42) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st44 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 44) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st45 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 45) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st46 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 46) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st47 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 47) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st48 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 48) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st50 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 50) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st52 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 52) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st53 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 53) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st54 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 54) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st55 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 55) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st56 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 56) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st57 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 57) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st58 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 58) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st59 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 59) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st60 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 60) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st61 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 61) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st62 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 62) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st64 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 64) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st65 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 65) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st66 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 66) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st67 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 67) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st68 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 68) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st69 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 69) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st70 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 70) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st71 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 71) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st72 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 72) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st73 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 73) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st74 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 74) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st76 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 76) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st77 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 77) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st78 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 78) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st79 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 79) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st80 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 80) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st82 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 82) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st83 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 83) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st84 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 84) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st85 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 85) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st87 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 87) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st88 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 88) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st89 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 89) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st91 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 91) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st92 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 92) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st93 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 93) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st94 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 94) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st95 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 95) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st96 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 96) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st97 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 97) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st98 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 98) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st99 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 99) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st100 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 100) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st102 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 102) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st104 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 104) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st105 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 105) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st106 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 106) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st107 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 107) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st110 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 110) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st111 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 111) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st112 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 112) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st114 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 114) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st115 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 115) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st116 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 116) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st117 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 117) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st119 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 119) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st120 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 120) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st122 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 122) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st123 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 123) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st124 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 124) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st126 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 126) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st127 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 127) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st128 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 128) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st129 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 129) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st130 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 130) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st133 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 133) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st134 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 134) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st135 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 135) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st136 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 136) :
    Inv (step prog s k v) := by
  mm_loc hp

end Proc.Mm
