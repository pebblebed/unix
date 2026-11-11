-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_tac

/-! The step theorem over scheduler/loop.lean's invariant, pcs 0
to 9 (scheduler/loop_step.lean joins the windows). -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

set_option maxHeartbeats 40000000 in
theorem inv_step_0_10 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 10) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 10 with hp
  · omega
  · loop_local hp   -- pc 0
  · exact Inv.init1 k v h hp   -- pc 1
  · loop_local hp   -- pc 2
  · exact Inv.init3 k v h hp   -- pc 3
  · loop_local hp   -- pc 4
  · loop_local hp   -- pc 5
  · loop_local hp   -- pc 6
  · loop_local hp   -- pc 7
  · loop_local hp   -- pc 8
  · by_cases hc : (s.cpu k).l "op" = 1   -- pc 9
    · loop_branch hp hc
    · loop_branch hp hc
  · omega

end Scheduler.Loop
