-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir_w1
import files.tmpfs_dir_w2
import files.tmpfs_dir_w3
import files.tmpfs_dir_w4

/-!
# files/tmpfs_dir_step.lean

The step theorem of files/tmpfs_dir.lean's program: `Inv` (files/
tmpfs_dir_inv.lean) is kept by every instruction of every CPU, and so
holds of every state reached. The windows are files/tmpfs_dir_w1.lean
to _w4.lean, modules Lean builds side by side; this is their join.
Written by files/tmpfs_dir_mkstep.py.
-/

set_option warningAsError true

namespace Files.TmpfsDir
open Model

variable {n : Nat}


set_option maxRecDepth 100000 in
/-- Every instruction keeps the invariant. -/
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hend : 381 ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc
  by_cases h20 : (s.cpu k).pc < 20
  · exact step_0 s k v h (by omega) h20
  by_cases h40 : (s.cpu k).pc < 40
  · exact step_20 s k v h (by omega) h40
  by_cases h60 : (s.cpu k).pc < 60
  · exact step_40 s k v h (by omega) h60
  by_cases h80 : (s.cpu k).pc < 80
  · exact step_60 s k v h (by omega) h80
  by_cases h100 : (s.cpu k).pc < 100
  · exact step_80 s k v h (by omega) h100
  by_cases h120 : (s.cpu k).pc < 120
  · exact step_100 s k v h (by omega) h120
  by_cases h140 : (s.cpu k).pc < 140
  · exact step_120 s k v h (by omega) h140
  by_cases h160 : (s.cpu k).pc < 160
  · exact step_140 s k v h (by omega) h160
  by_cases h180 : (s.cpu k).pc < 180
  · exact step_160 s k v h (by omega) h180
  by_cases h200 : (s.cpu k).pc < 200
  · exact step_180 s k v h (by omega) h200
  by_cases h220 : (s.cpu k).pc < 220
  · exact step_200 s k v h (by omega) h220
  by_cases h240 : (s.cpu k).pc < 240
  · exact step_220 s k v h (by omega) h240
  by_cases h260 : (s.cpu k).pc < 260
  · exact step_240 s k v h (by omega) h260
  by_cases h280 : (s.cpu k).pc < 280
  · exact step_260 s k v h (by omega) h280
  by_cases h300 : (s.cpu k).pc < 300
  · exact step_280 s k v h (by omega) h300
  by_cases h320 : (s.cpu k).pc < 320
  · exact step_300 s k v h (by omega) h320
  by_cases h340 : (s.cpu k).pc < 340
  · exact step_320 s k v h (by omega) h340
  by_cases h360 : (s.cpu k).pc < 360
  · exact step_340 s k v h (by omega) h360
  by_cases h380 : (s.cpu k).pc < 380
  · exact step_360 s k v h (by omega) h380
  by_cases h381 : (s.cpu k).pc < 381
  · exact step_380 s k v h (by omega) h381
  omega

end Files.TmpfsDir
