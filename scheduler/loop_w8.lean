-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_tac

/-! The step theorem over scheduler/loop.lean's invariant, pcs 70
to 79 (scheduler/loop_step.lean joins the windows). -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

set_option maxHeartbeats 40000000 in
theorem inv_step_70_80 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 70 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 80) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 70 .. 80 with hp
  · omega
  · loop_local hp   -- pc 70
  · by_cases hc : (s.cpu k).l "st" = YIELD   -- pc 71
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 72
  · loop_local hp   -- pc 73
  · by_cases hc : (s.cpu k).l "keep" = 1   -- pc 74
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 75
  · loop_local hp   -- pc 76
  · loop_local hp   -- pc 77
  · loop_local hp   -- pc 78
  · loop_local hp   -- pc 79
  · omega

end Scheduler.Loop
