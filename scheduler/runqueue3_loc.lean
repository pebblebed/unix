-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_lem

/-!
# scheduler/runqueue3_loc.lean

The steps of scheduler/runqueue3.lean's program that write no global
word, one theorem a pc (`inv_pcN`): each keeps the invariant of
scheduler/runqueue3_inv.lean. Most are `local_step`, evaluation at
the pc, printed by scheduler/runqueue3_mkstep.py (`loc`); the pop's
scan, the dead pcs, the removal's index (pc 114, which reads where
the thread stands from its membership words) and the two loads of a
base (94, 161: a base is a level) are by hand at the end.
-/

set_option warningAsError true
set_option maxRecDepth 4000

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

theorem inv_pc0 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 0) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 1 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 1) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 2, l := upd (s.cpu k).l "op" (if v < 3 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e]; local_step k h hp

theorem inv_pc2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 2) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "op" = 2
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 3 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 7 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc3 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 3) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 4, l := upd (s.cpu k).l "t" (if v < 64 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e]; local_step k h hp

theorem inv_pc4 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 4) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 5, l := upd (s.cpu k).l "t" ((s.cpu k).l "t" + 1) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc5 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 5) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 6, l := upd (s.cpu k).l "mode" (2) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc6 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 6) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 63 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc7 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 7) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "op" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 8 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 18 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc8 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 8) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 9, l := upd (s.cpu k).l "t" (if v < 64 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e]; local_step k h hp

theorem inv_pc9 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 9) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 10, l := upd (s.cpu k).l "t" ((s.cpu k).l "t" + 1) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc11 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 11) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "old" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 12 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 16 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc12 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 12) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 13, l := upd (s.cpu k).l "bp" (if v < 4 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e]; local_step k h hp

theorem inv_pc14 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 14) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 15, l := upd (s.cpu k).l "mode" (1) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc15 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 15) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 17 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc16 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 16) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 17, l := upd (s.cpu k).l "mode" (0) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc17 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 17) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 63 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc18 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 18) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 19, l := upd (s.cpu k).l "q" (if v < 16 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e]; local_step k h hp

theorem inv_pc19 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 19) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 20 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc21 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 21) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 22, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc22 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 22) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 26 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 23 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc23 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 23) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 24 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc24 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 24) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 25, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc25 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 25) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 22 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc26 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 26) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 27, l := upd (s.cpu k).l "p" (0) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc29 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 29) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 30, l := upd (s.cpu k).l "i" ((s.cpu k).l "q" * 4 + (s.cpu k).l "p") } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc30 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 30) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 31, l := upd (s.cpu k).l "t" (s.g "qhead" ((s.cpu k).l "i")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc32 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 32) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 33, l := upd (s.cpu k).l "lvl" ((s.cpu k).l "p") } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc33 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 33) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 34, l := upd (s.cpu k).l "p" (4) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc34 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 34) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 36 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc36 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 36) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 28 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc37 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 37) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "t" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 45 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 38 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc38 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 38) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 39, l := upd (s.cpu k).l "nx" (s.g "qnext" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 40) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "nx" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 43 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 41 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc42 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 42) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 43 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc44 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 44) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 45 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc45 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 45) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "t" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 48 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 46 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc47 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 47) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 48 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc49 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 49) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 50 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc50 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 50) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "t" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 62 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 51 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc51 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 51) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 52 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc52 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 52) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 53, l := upd (s.cpu k).l "b" (if v < 3 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e]; local_step k h hp

theorem inv_pc53 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 53) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "b" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 54 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 56 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc54 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 54) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 55, l := upd (s.cpu k).l "mode" (1) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc55 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 55) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 61 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc56 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 56) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "b" = 1
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 57 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 60 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc58 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 58) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 59, l := upd (s.cpu k).l "mode" (0) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc59 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 59) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 61 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc60 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 60) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 61, l := upd (s.cpu k).l "mode" (3) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc61 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 61) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 63 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc62 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 62) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 63, l := upd (s.cpu k).l "mode" (0) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc63 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 63) : Inv (step prog s k v) := by
  by_cases hc : 1 < (s.cpu k).l "mode"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 64 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 151 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc64 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 64) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 65, l := upd (s.cpu k).l "w" (if v < 2 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e]; local_step k h hp

theorem inv_pc65 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 65) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 66, l := upd (s.cpu k).l "pl" (if v < 4 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e]; local_step k h hp

theorem inv_pc66 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 66) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "w" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 67 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 69 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc68 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 68) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 70 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc71 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 71) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "self" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 74 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 72 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc73 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 73) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 149 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc74 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 74) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 75, l := upd (s.cpu k).l "on" (s.g "qof" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc75 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 75) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "on" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 76 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 79 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc76 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 76) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 77, l := upd (s.cpu k).l "rq" (0) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc77 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 77) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 146 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc79 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 79) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 80, l := upd (s.cpu k).l "q" ((s.cpu k).l "on" - 1) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc80 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 80) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 81 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc82 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 82) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 83, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc83 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 83) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 87 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 84 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc84 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 84) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 85 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc85 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 85) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 86, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc86 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 86) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 83 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc87 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 87) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 88, l := upd (s.cpu k).l "on" (s.g "qof" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc88 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 88) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "on" = (s.cpu k).l "q" + 1
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 94 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 89 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc90 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 90) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 91 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc91 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 91) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 92, l := upd (s.cpu k).l "rq" (0) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc92 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 92) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 146 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc95 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 95) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 96, l := upd (s.cpu k).l "sq" (0) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc96 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 96) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "sq" < (s.cpu k).l "bs"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 97 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 105 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc97 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 97) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 98, l := upd (s.cpu k).l "bk" (s.g "back" ((s.cpu k).l "t" * 4 + (s.cpu k).l "sq")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc98 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 98) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 99, l := upd (s.cpu k).l "ln" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "sq")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc99 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 99) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "bk" = (s.cpu k).l "ln"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 103 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 100 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc100 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 100) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 101, l := upd (s.cpu k).l "p" ((s.cpu k).l "sq") } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc101 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 101) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 106 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc103 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 103) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 104, l := upd (s.cpu k).l "sq" ((s.cpu k).l "sq" + 1) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc104 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 104) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 96 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc105 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 105) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 106, l := upd (s.cpu k).l "p" ((s.cpu k).l "bs") } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc106 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 106) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 107, l := upd (s.cpu k).l "lv" (s.g "qlv" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc107 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 107) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "lv" = (s.cpu k).l "p"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 108 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 113 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc109 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 109) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 110 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc110 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 110) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 111, l := upd (s.cpu k).l "rq" (1) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc111 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 111) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 146 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc113 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 113) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 114, l := upd (s.cpu k).l "lv" (s.g "qlv" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc115 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 115) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 116, l := upd (s.cpu k).l "pv" (s.g "qprev" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc116 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 116) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 117, l := upd (s.cpu k).l "nx" (s.g "qnext" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc117 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 117) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "pv" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 118 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 120 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc119 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 119) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 121 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc121 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 121) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "nx" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 122 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 124 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc123 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 123) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 125 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc125 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 125) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 126, l := upd (s.cpu k).l "i" ((s.cpu k).l "q" * 4 + (s.cpu k).l "p") } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc127 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 127) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 128, l := upd (s.cpu k).l "hh" (s.g "qhead" ((s.cpu k).l "i")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc128 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 128) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "hh" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 129 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 132 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc131 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 131) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 135 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc132 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 132) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 133, l := upd (s.cpu k).l "tl" (s.g "qtail" ((s.cpu k).l "i")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc144 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 144) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 145 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc137 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 137) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "lv" < (s.cpu k).l "p"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 138 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 143 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc139 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 139) : Inv (step prog s k v) := by
  by_cases hc : 2 < (s.cpu k).l "nb" + 1
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 140 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 142 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc140 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 140) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 141 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc141 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 141) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 142 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc142 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 142) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 143 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc146 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 146) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "rq" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 147 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 149 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc147 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 147) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 148 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc148 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 148) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 149 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc145 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 145) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 146, l := upd (s.cpu k).l "rq" (1) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc150 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 150) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 151 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc151 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 151) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "mode" = 1
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 152 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 189 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc152 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 152) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 153, l := upd (s.cpu k).l "q" (if v < 16 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e]; local_step k h hp

theorem inv_pc153 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 153) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 154 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc155 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 155) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 156, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc156 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 156) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 160 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 157 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc157 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 157) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 158 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc158 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 158) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 159, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc159 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 159) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 156 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc162 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 162) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 163, l := upd (s.cpu k).l "sq" (0) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc163 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 163) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "sq" < (s.cpu k).l "bs"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 164 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 172 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc164 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 164) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 165, l := upd (s.cpu k).l "bk" (s.g "back" ((s.cpu k).l "t" * 4 + (s.cpu k).l "sq")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc165 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 165) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 166, l := upd (s.cpu k).l "ln" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "sq")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc166 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 166) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "bk" = (s.cpu k).l "ln"
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 170 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 167 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc167 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 167) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 168, l := upd (s.cpu k).l "p" ((s.cpu k).l "sq") } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc168 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 168) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 173 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc170 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 170) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 171, l := upd (s.cpu k).l "sq" ((s.cpu k).l "sq" + 1) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc171 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 171) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 163 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc172 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 172) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 173, l := upd (s.cpu k).l "p" ((s.cpu k).l "bs") } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc173 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 173) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 174, l := upd (s.cpu k).l "i" ((s.cpu k).l "q" * 4 + (s.cpu k).l "p") } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc175 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 175) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 176, l := upd (s.cpu k).l "hh" (s.g "qhead" ((s.cpu k).l "i")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc176 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 176) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "hh" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 177 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 180 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc179 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 179) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 183 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc180 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 180) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 181, l := upd (s.cpu k).l "tl" (s.g "qtail" ((s.cpu k).l "i")) } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc187 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 187) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 188 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc188 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 188) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 189 } } := by
    step_simp hp
  rw [e]; local_step k h hp

theorem inv_pc189 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 189) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 190, l := upd (s.cpu k).l "lw" (if v < 4 then v else 0) } } := by
    step_simp hp <;> rfl
  rw [e]; local_step k h hp

theorem inv_pc190 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 190) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 0 } } := by
    step_simp hp
  rw [e]; local_step k h hp

/-! ## By hand -/

theorem inv_pc78 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 78) : Inv (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := h.q; exact absurd hp (hQ.cpus k).dead.1

theorem inv_pc93 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 93) : Inv (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := h.q; exact absurd hp (hQ.cpus k).dead.2.1

theorem inv_pc102 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 102) : Inv (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := h.q; exact absurd hp (hQ.cpus k).dead.2.2.1

theorem inv_pc112 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 112) : Inv (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := h.q; exact absurd hp (hQ.cpus k).dead.2.2.2.1

theorem inv_pc169 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 169) : Inv (step prog s k v) := by
  obtain ⟨Q, hQ⟩ := h.q; exact absurd hp (hQ.cpus k).dead.2.2.2.2

theorem inv_pc27 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 27) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 28, l := upd (s.cpu k).l "t" (0) } } := by
    step_simp hp
  rw [e]; local_step1 k h hp
  rename_i hf
  exact ⟨by omega, fun p' hp' => by omega⟩

theorem inv_pc28 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 28) : Inv (step prog s k v) := by
  -- The scan goes on while the level is one of the queue's four and
  -- no worse than the limit `lw`; what the invariant keeps of it is
  -- the first alone (the limit only ends the scan sooner).
  by_cases hc : (s.cpu k).l "p" < 4 ∧ (s.cpu k).l "p" < (s.cpu k).l "lw" + 1
  · have hc4 := hc.1
    have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 29 } } := by
      step_simp hp <;> simp [hc.1, hc.2]
    rw [e]; local_step1' k h hp hc4
    rename_i hf
    rcases hf with a | a
    · exact a
    · omega
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 37 } } := by
      have hc' : ¬ ((s.cpu k).l "p" < 4) ∨ ¬ ((s.cpu k).l "p" < (s.cpu k).l "lw" + 1) := by
        by_cases h4 : (s.cpu k).l "p" < 4
        · exact Or.inr (fun h' => hc ⟨h4, h'⟩)
        · exact Or.inl h4
      rcases hc' with h' | h' <;>
        simp [step, prog_eq, hp, execInstr, Expr.eval, Cond.eval, Ref.at, h']
    rw [e]; local_step1' k h hp hc
    rename_i hf
    rcases hf with a | a
    · exact Or.inl a.1
    · exact Or.inr a

theorem inv_pc31 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 31) : Inv (step prog s k v) := by
  by_cases hc : (s.cpu k).l "t" = 0
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 35 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step1' k h hp hc
    rename_i hf
    refine ⟨hf.1, emptyBelow_succ hf.2.2.2 ?_⟩
    have := hf.2.2.1; rw [hf.2.1] at this; exact this
  · have e : step prog s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 32 } } := by
      step_simp hp <;> simp [hc]
    rw [e]; local_step' k h hp hc

theorem inv_pc35 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 35) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 36, l := upd (s.cpu k).l "p" ((s.cpu k).l "p" + 1) } } := by
    step_simp hp
  rw [e]; local_step1 k h hp
  rename_i hf
  exact Or.inl ⟨hf.1, by omega, hf.2.2⟩

theorem inv_pc114 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 114) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 115, l := upd (s.cpu k).l "i" ((s.cpu k).l "q" * 4 + (s.cpu k).l "lv") } } := by
    step_simp hp
  rw [e]; local_step1 k h hp
  rename_i Q hQ hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have hm := hQ.ofMem ((s.cpu k).l "t") (by omega)
    (h.not_unlinked hQ (by unfold inCrit; omega) h4 (by unfold unlinked; omega))
  rw [h4, ← h5] at hm
  exact ⟨h1, h2, h3, h4, hm.1, hm.2⟩

theorem inv_pc70 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 70) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 71, l := upd (s.cpu k).l "self" ((s.cpu k).l "mode" - 2) } } := by
    step_simp hp
  rw [e]; local_step3 k h hp
  · intro τ
    (simp [own, arr, popped, run, pre, enq, BLOCKED, hp]) <;> omega
  · have hr := h.roles k
    simp [RoleOK, arr, popped, run, pre, enq, moving, BLOCKED, hp] at hr ⊢
    intro h0 h1; exact hr h0 (by omega)
  · intro Q hQ
    have hf := hQ.cpus k
    (simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, hp] at hf ⊢) <;> omega

theorem inv_pc149 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 149) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 150, l := upd (s.cpu k).l "mode" ((s.cpu k).l "self") } } := by
    step_simp hp
  rw [e]; local_step3 k h hp
  · intro τ
    (simp [own, arr, popped, run, pre, enq, BLOCKED, hp]) <;> omega
  · have hr := h.roles k
    simp [RoleOK, arr, popped, run, pre, enq, moving, BLOCKED, hp] at hr ⊢
    intro h1; exact Or.inr (hr (by omega) h1)
  · intro Q hQ
    have hf := hQ.cpus k
    (simp [cpuOK_iff, found, notFound, NPRIO, NTHREADS, hp] at hf ⊢) <;> omega

theorem inv_pc94 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 94) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 95, l := upd (s.cpu k).l "bs" (s.g "prio" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e]; local_step1 k h hp
  rename_i hf
  have hpr := h.prio ((s.cpu k).l "t")
  simp only [NPRIO] at hpr
  first | exact ⟨hf.1, hf.2.1, hf.2.2, hpr⟩ | exact ⟨hf.1, hf.2, hpr⟩ | exact ⟨hf, hpr⟩ | omega

theorem inv_pc161 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 161) : Inv (step prog s k v) := by
  have e : step prog s k v =
      { s with cpu := upd s.cpu k { s.cpu k with pc := 162, l := upd (s.cpu k).l "bs" (s.g "prio" ((s.cpu k).l "t")) } } := by
    step_simp hp
  rw [e]; local_step1 k h hp
  rename_i hf
  have hpr := h.prio ((s.cpu k).l "t")
  simp only [NPRIO] at hpr
  first | exact ⟨hf.1, hf.2.1, hf.2.2, hpr⟩ | exact ⟨hf.1, hf.2, hpr⟩ | exact ⟨hf, hpr⟩ | omega

end Scheduler.RunQueue3
