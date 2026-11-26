-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_held_step

/-!
# files/tmpfs_held_w2.lean

files/tmpfs_held_inv.lean's invariant across a step of each
instruction of files/tmpfs_held.lean's program that writes no shared
word, pcs 94 to 187 (files/tmpfs_held_step.lean has the lemma and
the tactics; PLAN.md, x-tmpfs-held-emit): a lookup, a create, a
duplicate, an unmount to its answer (busy's two loads among them),
the puts' choices and a name's making. An assignment, a load, a jump
or a `choose` by `th_loc`, a branch by `th_br`.
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false
-- `step_simp` reads the instruction out of a literal of 279.
set_option maxRecDepth 100000

namespace Files.TmpfsHeld
open Model

variable {n : Nat}

theorem st94 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 94) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st95 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 95) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st96 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 96) :
    Inv (step prog s k v) := by
  th_br hp

theorem st98 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 98) :
    Inv (step prog s k v) := by
  th_br hp

theorem st99 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 99) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st100 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 100) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st101 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 101) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st102 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 102) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st103 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 103) :
    Inv (step prog s k v) := by
  th_br hp

theorem st105 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 105) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st106 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 106) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st108 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 108) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st109 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 109) :
    Inv (step prog s k v) := by
  th_br hp

theorem st110 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 110) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st111 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 111) :
    Inv (step prog s k v) := by
  th_br hp

theorem st113 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 113) :
    Inv (step prog s k v) := by
  th_br hp

theorem st115 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 115) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st116 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 116) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st117 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 117) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st118 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 118) :
    Inv (step prog s k v) := by
  th_br hp

theorem st119 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 119) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st120 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 120) :
    Inv (step prog s k v) := by
  th_br hp

theorem st121 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 121) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st122 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 122) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st123 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 123) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st124 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 124) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st125 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 125) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st126 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 126) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st127 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 127) :
    Inv (step prog s k v) := by
  th_br hp

theorem st129 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 129) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st130 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 130) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st131 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 131) :
    Inv (step prog s k v) := by
  th_br hp

theorem st132 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 132) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st133 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 133) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st134 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 134) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st135 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 135) :
    Inv (step prog s k v) := by
  th_br hp

theorem st137 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 137) :
    Inv (step prog s k v) := by
  th_br hp

theorem st138 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 138) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st139 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 139) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st140 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 140) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st141 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 141) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st142 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 142) :
    Inv (step prog s k v) := by
  th_br hp

theorem st143 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 143) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st144 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 144) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st145 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 145) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st146 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 146) :
    Inv (step prog s k v) := by
  th_br hp

theorem st148 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 148) :
    Inv (step prog s k v) := by
  th_br hp

theorem st149 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 149) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st150 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 150) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st151 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 151) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st152 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 152) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st153 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 153) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st155 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 155) :
    Inv (step prog s k v) := by
  th_br hp

theorem st156 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 156) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st157 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 157) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st158 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 158) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st159 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 159) :
    Inv (step prog s k v) := by
  th_br hp

theorem st161 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 161) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st162 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 162) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st163 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 163) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st164 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 164) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st165 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 165) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st167 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 167) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st168 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 168) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st169 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 169) :
    Inv (step prog s k v) := by
  th_br hp

theorem st170 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 170) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st171 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 171) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st172 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 172) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st173 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 173) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st174 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 174) :
    Inv (step prog s k v) := by
  th_br hp

theorem st175 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 175) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st176 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 176) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st177 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 177) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st178 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 178) :
    Inv (step prog s k v) := by
  th_br hp

theorem st180 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 180) :
    Inv (step prog s k v) := by
  th_br hp

theorem st181 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 181) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st182 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 182) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st183 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 183) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st187 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 187) :
    Inv (step prog s k v) := by
  th_loc hp

end Files.TmpfsHeld
