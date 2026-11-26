-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_held_step

/-!
# files/tmpfs_held_w1.lean

files/tmpfs_held_inv.lean's invariant across a step of each
instruction of files/tmpfs_held.lean's program that writes no shared
word, pcs 2 to 93 (files/tmpfs_held_step.lean has the lemma and the
tactics; PLAN.md, x-tmpfs-held-emit): the round's dispatch, the
unmounter's rounds and the teardown's loop, the mount's making, a
crossing and an unlink. An assignment, a load, a jump or a `choose`
by `th_loc`, a branch by `th_br`. One is by hand: 24, the teardown's
cursor moving on, where "the nodes behind it are freed" takes the
node it leaves. The instructions that write a shared word are
files/tmpfs_held_w4.lean's to tmpfs_held_w6.lean's.
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false
-- `step_simp` reads the instruction out of a literal of 279.
set_option maxRecDepth 100000

namespace Files.TmpfsHeld
open Model

variable {n : Nat}

theorem st2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 2) :
    Inv (step prog s k v) := by
  th_br hp

theorem st3 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 3) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st4 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 4) :
    Inv (step prog s k v) := by
  th_br hp

theorem st5 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 5) :
    Inv (step prog s k v) := by
  th_br hp

theorem st6 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 6) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st7 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 7) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st8 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 8) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st9 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 9) :
    Inv (step prog s k v) := by
  th_br hp

theorem st10 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 10) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st11 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 11) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st12 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 12) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st13 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 13) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st14 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 14) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st15 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 15) :
    Inv (step prog s k v) := by
  th_br hp

theorem st17 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 17) :
    Inv (step prog s k v) := by
  th_br hp

theorem st19 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 19) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st20 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 20) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st23 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 23) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st24 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 24) :
    Inv (step prog s k v) := by
  th_factsL hp
  step_simp hp prog_eq
  refine Inv.local h k _ rfl ?_ ?_ ?_ ?_ ?_
  · constructor <;> th_cl hp
  · th_lkf hp
    constructor <;> th_lk hp
  · constructor <;> (try th_cl hp)
    intro _ y hy1 hy2
    th_rd [hp] at hy2
    by_cases e : y = (s.cpu k).l "x"
    · subst e; exact f_tdCur
    · exact f_tdDone y hy1 (by omega)
  · th_lkf hp
    th_roles hp
  · th_lkf hp
    (try th_rd [hp]) <;> (try simp_all)

theorem st25 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 25) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st27 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 27) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st28 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 28) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st29 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 29) :
    Inv (step prog s k v) := by
  th_br hp

theorem st30 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 30) :
    Inv (step prog s k v) := by
  th_br hp

theorem st32 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 32) :
    Inv (step prog s k v) := by
  th_br hp

theorem st39 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 39) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 40) :
    Inv (step prog s k v) := by
  th_br hp

theorem st42 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 42) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st43 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 43) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st45 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 45) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st46 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 46) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st47 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 47) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st48 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 48) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st49 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 49) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st50 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 50) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st51 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 51) :
    Inv (step prog s k v) := by
  th_br hp

theorem st53 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 53) :
    Inv (step prog s k v) := by
  th_br hp

theorem st54 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 54) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st55 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 55) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st56 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 56) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st57 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 57) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st58 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 58) :
    Inv (step prog s k v) := by
  th_br hp

theorem st60 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 60) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st61 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 61) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st62 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 62) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st64 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 64) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st65 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 65) :
    Inv (step prog s k v) := by
  th_br hp

theorem st66 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 66) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st67 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 67) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st68 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 68) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st69 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 69) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st70 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 70) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st71 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 71) :
    Inv (step prog s k v) := by
  th_br hp

theorem st73 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 73) :
    Inv (step prog s k v) := by
  th_br hp

theorem st74 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 74) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st75 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 75) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st76 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 76) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st77 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 77) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st78 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 78) :
    Inv (step prog s k v) := by
  th_br hp

theorem st80 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 80) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st81 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 81) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st83 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 83) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st84 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 84) :
    Inv (step prog s k v) := by
  th_br hp

theorem st85 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 85) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st86 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 86) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st87 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 87) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st88 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 88) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st89 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 89) :
    Inv (step prog s k v) := by
  th_br hp

theorem st90 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 90) :
    Inv (step prog s k v) := by
  th_br hp

theorem st91 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 91) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st92 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 92) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st93 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 93) :
    Inv (step prog s k v) := by
  th_loc hp

end Files.TmpfsHeld
