-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm_step

/-!
# proc/mm_w1.lean

proc/mm_inv.lean's invariant across a step of each instruction of
proc/mm.lean's program that writes no shared word, pcs 2 to 102
(proc/mm_step.lean has the lemma and the tactics; PLAN.md, p7): an
assignment, a load, a jump or a label by `mm_loc`, a branch by
`mm_br`, a `choose` by `mm_ch`, and the two jumps after a `ret`
that no run reaches by `mm_dead`. The instructions that write a
shared word are proc/mm_w3.lean's and mm_w4.lean's.
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Proc.Mm
open Model

variable {n : Nat}

theorem st2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 2) :
    Inv (step prog s k v) := by
  mm_loc hp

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
  mm_br hp

theorem st10 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 10) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st11 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 11) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st12 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 12) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st13 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 13) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st14 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 14) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st15 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 15) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st17 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 17) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st19 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 19) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st20 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 20) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st21 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 21) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st22 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 22) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st24 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 24) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st25 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 25) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st27 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 27) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st28 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 28) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st29 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 29) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st30 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 30) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st31 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 31) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st32 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 32) :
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
  mm_loc hp

theorem st39 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 39) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 40) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st41 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 41) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st42 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 42) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st43 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 43) :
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

theorem st48 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 48) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st49 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 49) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st50 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 50) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st51 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 51) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st52 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 52) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st53 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 53) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st54 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 54) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st55 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 55) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st56 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 56) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st57 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 57) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st58 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 58) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st60 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 60) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st61 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 61) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st62 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 62) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st63 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 63) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st64 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 64) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st66 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 66) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st67 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 67) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st68 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 68) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st69 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 69) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st71 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 71) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st72 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 72) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st73 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 73) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st74 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 74) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st75 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 75) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st76 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 76) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st77 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 77) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st79 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 79) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st81 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 81) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st82 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 82) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st83 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 83) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st84 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 84) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st86 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 86) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st87 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 87) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st89 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 89) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st90 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 90) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st91 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 91) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st92 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 92) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st94 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 94) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st95 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 95) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st96 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 96) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st97 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 97) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st98 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 98) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st101 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 101) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st102 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 102) :
    Inv (step prog s k v) := by
  mm_loc hp

end Proc.Mm
