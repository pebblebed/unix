-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_held_step

/-!
# files/tmpfs_held_w3.lean

files/tmpfs_held_inv.lean's invariant across a step of each
instruction of files/tmpfs_held.lean's program that writes no shared
word, pcs 188 to 278 (files/tmpfs_held_step.lean has the lemma and
the tactics; PLAN.md, x-tmpfs-held-emit): the three functions that
are emitted, and vnode_put: tmpfs_hand_out's loop and its branches,
the loops of the counts down, tmpfs_held_release. An assignment, a
load or a jump by `th_loc`, a branch by `th_br`.
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false
-- `step_simp` reads the instruction out of a literal of 279.
set_option maxRecDepth 100000

namespace Files.TmpfsHeld
open Model

variable {n : Nat}

theorem st188 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 188) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st189 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 189) :
    Inv (step prog s k v) := by
  th_br hp

theorem st190 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 190) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st191 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 191) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st192 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 192) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st193 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 193) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st194 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 194) :
    Inv (step prog s k v) := by
  th_br hp

theorem st195 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 195) :
    Inv (step prog s k v) := by
  th_br hp

theorem st197 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 197) :
    Inv (step prog s k v) := by
  th_br hp

theorem st198 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 198) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st199 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 199) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st200 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 200) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st201 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 201) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st202 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 202) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st203 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 203) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st204 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 204) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st205 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 205) :
    Inv (step prog s k v) := by
  th_br hp

theorem st207 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 207) :
    Inv (step prog s k v) := by
  th_br hp

theorem st208 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 208) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st209 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 209) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st210 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 210) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st211 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 211) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st212 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 212) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st213 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 213) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st214 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 214) :
    Inv (step prog s k v) := by
  th_br hp

theorem st217 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 217) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st218 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 218) :
    Inv (step prog s k v) := by
  th_br hp

theorem st220 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 220) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st221 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 221) :
    Inv (step prog s k v) := by
  th_br hp

theorem st222 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 222) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st224 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 224) :
    Inv (step prog s k v) := by
  th_br hp

theorem st225 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 225) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st227 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 227) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st228 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 228) :
    Inv (step prog s k v) := by
  th_br hp

theorem st229 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 229) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st231 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 231) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st232 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 232) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st233 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 233) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st234 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 234) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st235 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 235) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st236 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 236) :
    Inv (step prog s k v) := by
  th_br hp

theorem st237 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 237) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st239 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 239) :
    Inv (step prog s k v) := by
  th_br hp

theorem st240 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 240) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st242 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 242) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st243 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 243) :
    Inv (step prog s k v) := by
  th_br hp

theorem st244 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 244) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st245 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 245) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st247 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 247) :
    Inv (step prog s k v) := by
  th_br hp

theorem st248 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 248) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st250 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 250) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st251 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 251) :
    Inv (step prog s k v) := by
  th_br hp

theorem st252 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 252) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st254 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 254) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st255 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 255) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st257 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 257) :
    Inv (step prog s k v) := by
  th_br hp

theorem st258 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 258) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st260 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 260) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st261 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 261) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st262 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 262) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st263 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 263) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st264 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 264) :
    Inv (step prog s k v) := by
  th_br hp

theorem st265 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 265) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st266 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 266) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st268 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 268) :
    Inv (step prog s k v) := by
  th_br hp

theorem st269 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 269) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st271 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 271) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st272 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 272) :
    Inv (step prog s k v) := by
  th_br hp

theorem st273 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 273) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st275 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 275) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st276 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 276) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st277 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 277) :
    Inv (step prog s k v) := by
  th_loc hp

theorem st278 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 278) :
    Inv (step prog s k v) := by
  th_loc hp

end Files.TmpfsHeld
