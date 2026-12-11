-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm_step

/-!
# proc/mm_w2.lean

proc/mm_inv.lean's invariant across a step of each instruction of
proc/mm.lean's program that writes no shared word, pcs 137 to 270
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

theorem st137 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 137) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st138 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 138) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st140 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 140) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st141 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 141) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st143 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 143) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st144 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 144) :
    Inv (step prog s k v) := by
  mm_br hp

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
  mm_br hp

theorem st150 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 150) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st151 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 151) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st154 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 154) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st155 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 155) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st156 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 156) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st157 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 157) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st158 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 158) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st159 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 159) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st160 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 160) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st162 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 162) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st163 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 163) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st165 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 165) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st166 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 166) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st168 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 168) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st169 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 169) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st170 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 170) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st171 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 171) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st172 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 172) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st174 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 174) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st175 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 175) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st176 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 176) :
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
  mm_br hp

theorem st182 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 182) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st183 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 183) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st184 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 184) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st185 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 185) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st187 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 187) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st189 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 189) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st190 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 190) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st191 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 191) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st192 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 192) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st193 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 193) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st194 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 194) :
    Inv (step prog s k v) := by
  mm_dead hp

theorem st195 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 195) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st196 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 196) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st197 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 197) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st198 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 198) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st200 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 200) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st201 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 201) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st202 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 202) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st203 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 203) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st204 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 204) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st205 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 205) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st206 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 206) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st208 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 208) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st209 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 209) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st210 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 210) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st211 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 211) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st212 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 212) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st213 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 213) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st214 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 214) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st217 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 217) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st219 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 219) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st220 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 220) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st222 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 222) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st225 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 225) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st226 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 226) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st227 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 227) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st228 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 228) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st229 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 229) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st230 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 230) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st231 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 231) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st232 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 232) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st233 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 233) :
    Inv (step prog s k v) := by
  mm_ch hp

theorem st234 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 234) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st236 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 236) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st238 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 238) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st239 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 239) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st240 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 240) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st241 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 241) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st243 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 243) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st244 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 244) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st245 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 245) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st246 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 246) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st248 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 248) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st249 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 249) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st251 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 251) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st252 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 252) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st253 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 253) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st254 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 254) :
    Inv (step prog s k v) := by
  mm_dead hp

theorem st256 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 256) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st257 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 257) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st259 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 259) :
    Inv (step prog s k v) := by
  mm_br hp

theorem st260 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 260) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st262 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 262) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st263 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 263) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st268 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 268) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st269 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 269) :
    Inv (step prog s k v) := by
  mm_loc hp

theorem st270 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 270) :
    Inv (step prog s k v) := by
  mm_loc hp

end Proc.Mm
