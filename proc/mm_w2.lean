-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm_step

/-!
# proc/mm_w2.lean

proc/mm_inv.lean's invariant across a step of each instruction of
proc/mm.lean's program that writes no shared word, pcs 103 to 200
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

theorem st103 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 103) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st104 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 104) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st105 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 105) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st106 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 106) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st108 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 108) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st109 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 109) :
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
  mm_loc hp

theorem st118 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 118) :
    Inv (step prog s k v) := by
  mm_br hp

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
  mm_loc hp

theorem st127 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 127) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st128 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 128) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st129 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 129) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st131 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 131) :
    Inv (step prog s k v) := by
  mm_br hp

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
  mm_br hp

theorem st137 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 137) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st138 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 138) :
    Inv (step prog s k v) := by
  mm_dead hp

theorem st139 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 139) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st140 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 140) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st141 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 141) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st142 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 142) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st144 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 144) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st145 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 145) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st146 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 146) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st147 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 147) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st148 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 148) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st149 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 149) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st150 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 150) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st152 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 152) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st153 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 153) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st154 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 154) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st155 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 155) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st156 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 156) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st158 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 158) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st159 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 159) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st161 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 161) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st164 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 164) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st165 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 165) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st166 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 166) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st167 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 167) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st168 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 168) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st169 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 169) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st170 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 170) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st171 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 171) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st172 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 172) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st173 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 173) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st175 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 175) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st177 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 177) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st178 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 178) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st179 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 179) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st180 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 180) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st182 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 182) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st183 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 183) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st184 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 184) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st185 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 185) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st187 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 187) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st188 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 188) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st190 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 190) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st191 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 191) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st192 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 192) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st193 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 193) :
    Inv (step prog s k v) := by
  mm_dead hp

theorem st198 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 198) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st199 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 199) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st200 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 200) :
    Inv (step prog s k v) := by
  mm_loc hp

end Proc.Mm
