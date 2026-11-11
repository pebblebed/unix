-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_tac

/-! The step theorem over scheduler/loop.lean's invariant, pcs 20
to 29 (scheduler/loop_step.lean joins the windows). -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

set_option maxHeartbeats 40000000 in
theorem inv_step_20_30 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 20 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 30) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 20 .. 30 with hp
  · omega
  · loop_local hp   -- pc 20
  · loop_local hp   -- pc 21
  · by_cases hc : (s.cpu k).l "more" = 1   -- pc 22
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 23
  · loop_local hp   -- pc 24
  · exact Inv.wakeCas k v h hp   -- pc 25
  · by_cases hc : (s.cpu k).l "old" = BLOCKED   -- pc 26
    · loop_branch hp hc
    · loop_branch hp hc
  · loop_local hp   -- pc 27
  · exact Inv.ctxinit k v h hp   -- pc 28
  · loop_local hp   -- pc 29
  · omega

end Scheduler.Loop
