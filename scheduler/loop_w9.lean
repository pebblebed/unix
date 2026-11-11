-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_tac

/-! The step theorem over scheduler/loop.lean's invariant, pcs 80
to 89 (scheduler/loop_step.lean joins the windows). -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

set_option maxHeartbeats 40000000 in
theorem inv_step_80_90 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 80 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 90) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 80 .. 90 with hp
  · omega
  · loop_local hp   -- pc 80
  · loop_local hp   -- pc 81
  · loop_local hp   -- pc 82
  · loop_local hp   -- pc 83
  · by_cases hc : (s.cpu k).l "dosw" = 1   -- pc 84
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 85
  · loop_local hp   -- pc 86
  · loop_local hp   -- pc 87
  · loop_local hp   -- pc 88
  · loop_local hp   -- pc 89
  · omega

end Scheduler.Loop
