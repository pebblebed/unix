-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_tac

/-! The step theorem over scheduler/loop.lean's invariant, pcs 90
to 99 (scheduler/loop_step.lean joins the windows). -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

set_option maxHeartbeats 40000000 in
theorem inv_step_90_100 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 90 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 100) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 90 .. 100 with hp
  · omega
  · exact Inv.switch k v h hp   -- pc 90
  · by_cases hc : (s.cpu k).l "fresh" = 1   -- pc 91
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 92
  · loop_local hp   -- pc 93
  · loop_local hp   -- pc 94
  · loop_local hp   -- pc 95
  · loop_local hp   -- pc 96
  · loop_local hp   -- pc 97
  · loop_local hp   -- pc 98
  · loop_local hp   -- pc 99
  · omega

end Scheduler.Loop
